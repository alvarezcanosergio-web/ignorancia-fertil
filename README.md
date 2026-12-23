# El teorema de la ignorancia fértil: comprobación en Lean

[![comprobar](https://github.com/alvarezcanosergio-web/ignorancia-fertil/actions/workflows/comprobar.yml/badge.svg)](https://github.com/alvarezcanosergio-web/ignorancia-fertil/actions/workflows/comprobar.yml)

<div align="justify">

¿Cuánto puede ignorar cada persona sin que una civilización deje de funcionar? ¿Y qué se pierde cuando quien sabe es una máquina? El teorema de la ignorancia fértil responde con cuatro relaciones. Aquí están el [texto completo](teorema-de-la-ignorancia-fertil-v6.2.pdf), de 32 páginas, y todo lo necesario para repetir su comprobación. También hay una [presentación del teorema](https://strangeloopfactory.com/ignorancia-fertil).

| Relación | Qué dice |
| --- | --- |
| Dilución | De media, cada persona posee la fracción r/N del saber en uso, y nadie más de k/K. |
| Capacidad | El saber que sostiene una población tiene un máximo: K ≤ (N/ρ)·(k − ι·c)/(1 + ι·φ). Usar sin entender tiene un coste acotado si λβ < 1. |
| Cobertura | La parte del saber en uso que dominan las personas no pasa de N·k/(ρ·K). |
| Control | Sin nadie que sepa, solo se puede corregir lo que las interfaces dejan ver. |

N son las personas, K los saberes en uso, k lo que cabe en una cabeza, r las personas que dominan un saber de media y ρ el mínimo exigido, ι el coste de cada uso, c los usos que no son insumos, φ los saberes ajenos que se necesitan por cada saber propio, β los insumos de cada saber y λ la probabilidad de que uno obligue a mirar dentro.

El enunciado completo es `ignorancia_fertil`, al final de [IgnoranciaFertil.lean](IgnoranciaFertil.lean).

## Repetir la comprobación

**Sin instalar nada:** [abre el fichero en el editor web de Lean](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Falvarezcanosergio-web%2Fignorancia-fertil%2Fmain%2FIgnoranciaFertil.lean&project=mathlib-v4.33.0). Tarda unos minutos. Al terminar, «All Messages» muestra 55 mensajes informativos y ningún error.

Con Lean 4.33.0 instalado:

```
lean IgnoranciaFertil.lean
```

Tarda alrededor de un minuto. Si todo está demostrado, solo imprime los axiomas de los que depende cada uno de los 55 resultados principales. Un hueco aparecería como `sorryAx`.

`./comprobar.sh` hace además otras dos revisiones: la del núcleo de Lean sobre el fichero compilado y la de [nanoda](https://github.com/ammkrn/nanoda_lib), un comprobador independiente escrito en Rust. GitHub ejecuta las tres con cada cambio.

## Qué no demuestra

Lean comprueba la lógica. No dice si el modelo describe bien el mundo, si el resultado es nuevo ni si el enunciado formal dice lo mismo que el texto. Eso tiene que juzgarlo una persona. La cabecera del fichero detalla qué partes del texto quedan fuera.

## Autoría

La pregunta y la dirección son de Sergio Álvarez Cano. El modelo, las demostraciones y este código los ha desarrollado una inteligencia artificial, Claude, de Anthropic, por encargo suyo y bajo su dirección. Otra, Qwen, de Alibaba, revisó el borrador.

El [texto completo](teorema-de-la-ignorancia-fertil-v6.2.pdf) es un borrador sin revisión por pares (versión 6.2, 23 de diciembre de 2026).

Para citarlo: Álvarez Cano, S. (2026). *El teorema de la ignorancia fértil* (versión 6.2). https://github.com/alvarezcanosergio-web/ignorancia-fertil

## In English

A civilization works even though each of its members ignores almost everything that sustains it. This repository contains the Lean 4 proofs of the *theorem of fertile ignorance*, which states how much know-how a population can sustain, how much of it people can hold once machines hold it too, and what can no longer be corrected when nobody knows. The main statement is `ignorancia_fertil`. [Check it in your browser](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Falvarezcanosergio-web%2Fignorancia-fertil%2Fmain%2FIgnoranciaFertil.lean&project=mathlib-v4.33.0), run `lean IgnoranciaFertil.lean`, or run `./comprobar.sh` to add a kernel replay and an independent check with nanoda. The [accompanying paper](teorema-de-la-ignorancia-fertil-v6.2.pdf) is an unrefereed draft in Spanish, with an English abstract.

</div>
