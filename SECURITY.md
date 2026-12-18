# Reporting a proof or generated-code issue

[Français](SECURITY.fr.md) · **English**

aizelin-secure-boot is a research project with no "production" release. Please still report, privately first:

- a **flaw in a proof**: a counterexample to a statement, an unlisted axiom or admitted lemma, a gap between what a document says and what the code proves;
- a **flaw in the code**: a bedrock2 function or its compiled RV32IM image behaving differently from its specification;
- a **forgotten or understated assumption** in the README or in `docs/`.

## Affected versions

The `main` branch.

## How

Use GitHub's private reporting (*Security → Report a vulnerability*) on the repository. Failing that, open an *issue* without exploitable detail and ask for a contact. Give the commit, the statement concerned and, if possible, the command that reproduces it.

A fix or a correction in the documentation is published crediting the reporter, if they wish.

## Response times

The project is maintained with no service commitment: **no response or fix time is guaranteed**.

## Out of scope

The code is not hardened against a physical attacker or side channels (timing, power) beyond what a document explicitly states; a claim about timing exists only where the documentation makes it.
