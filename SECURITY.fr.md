# Signaler un problème de preuve ou de code engendré

**Français** · [English](SECURITY.md)

aizelin-secure-boot est un projet de recherche, sans version « en production ». Sont pourtant à signaler, en privé d'abord :

- une **faille dans une preuve** : contre-exemple à un énoncé, axiome ou lemme admis non listé, écart entre ce que dit un document et ce que prouve le code ;
- une **faille dans le code** : une fonction bedrock2 ou son image RV32IM compilée qui se comporte autrement que sa spécification ;
- une **hypothèse oubliée ou minimisée** dans le README ou dans `docs/`.

## Versions concernées

La branche `main`.

## Comment

Utiliser le signalement privé de GitHub (*Security → Report a vulnerability*) sur le dépôt. À défaut, ouvrir une *issue* sans détail exploitable et demander un contact. Donner le commit, l'énoncé concerné et, si possible, la commande qui reproduit.

Une correction ou une rectification de la documentation est publiée en créditant la personne qui a signalé, si elle le souhaite.

## Délais

Le projet est maintenu sans engagement de service : **aucun délai de réponse ni de correction n'est garanti**.

## Hors périmètre

Le code n'est pas durci contre un attaquant physique ni contre les canaux auxiliaires (temps, consommation), au-delà de ce qu'un document énonce explicitement ; une affirmation sur le temps d'exécution n'existe que là où la documentation la fait.
