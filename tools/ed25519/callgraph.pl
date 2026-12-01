#!/usr/bin/perl
# Graphe d appels de l image RV32IM de fs_total (jal ra) : portee depuis ed25519_verify, octets morts.
# Usage : perl callgraph.pl DOSSIER   (DOSSIER contient ed25519-j5-code.out et ed25519-j5-finfo.out, sorties de proofs/Ed25519J5Size.v)
use strict; use warnings;
my $d = shift @ARGV;
local $/;
open(my $f, "<", "$d/ed25519-j5-code.out") or die; my $t = <$f>; close $f;
my @w = map { $_ + 0 } ($t =~ /(\d+)/g);
open($f, "<", "$d/ed25519-j5-finfo.out") or die; my $fi = <$f>; close $f;
my %off; while ($fi =~ /\(\s*"([^"]+)"\s*,\s*(\d+)\s*\)/g) { $off{$1} = $2 }
$fi =~ s/\s+//g;
my @names = sort { $off{$a} <=> $off{$b} } keys %off;
my $total = 4 * scalar(@w);
printf("mots=%d octets=%d fonctions=%d\n", scalar(@w), $total, scalar(@names));
my %size; for my $i (0..$#names) { my $end = $i < $#names ? $off{$names[$i+1]} : $total; $size{$names[$i]} = $end - $off{$names[$i]} }
sub fun_of { my $a = shift; my $r; for my $n (@names) { if ($off{$n} <= $a) { $r = $n } else { last } } $r }
my %calls;
for my $i (0..$#w) {
  my $x = $w[$i] & 0xFFFFFFFF;
  next unless (($x & 0x7F) == 0x6F) && ((($x >> 7) & 0x1F) == 1);
  my $imm = ((($x >> 31) & 1) << 20) | ((($x >> 12) & 0xFF) << 12) | ((($x >> 20) & 1) << 11) | ((($x >> 21) & 0x3FF) << 1);
  $imm -= (1 << 21) if $imm & (1 << 20);
  my $pc = 4 * $i; my $tg = $pc + $imm;
  my $cf = fun_of($pc); my $tf = fun_of($tg);
  next unless defined $tf;
  if ($off{$tf} != $tg) { print "ATTENTION: jal dans $cf vers $tg (milieu de $tf)\n" }
  $calls{$cf}{$tf}++ if $cf ne $tf;
}
my %seen; my @q = ("ed25519_verify");
while (@q) { my $n = shift @q; next if $seen{$n}++; push @q, keys %{ $calls{$n} || {} } }
my ($live, $dead) = (0, 0);
print "--- atteignables depuis ed25519_verify :\n";
for my $n (@names) { if ($seen{$n}) { $live += $size{$n} } }
print "--- NON atteignables :\n";
for my $n (@names) { unless ($seen{$n}) { printf("  %-22s %6d o\n", $n, $size{$n}); $dead += $size{$n} } }
printf("vivant=%d o, mort=%d o, total=%d o\n", $live, $dead, $live + $dead);
print "--- appelants de chaque fonction atteignable (nb de sites) :\n";
my %callers; for my $c (keys %calls) { for my $t (keys %{ $calls{$c} }) { $callers{$t}{$c} = $calls{$c}{$t} } }
for my $n (@names) { next unless $seen{$n}; my @c = map { "$_($callers{$n}{$_})" } sort keys %{ $callers{$n} || {} }; printf("  %-20s %5d o  <- %s\n", $n, $size{$n}, join(" ", @c)) }
