# Logro #37 — Teorema #589 de MILO (`cierre_posI_mp_mp_c1`)

**Cierre incondicional de Posición I `(-1, +1)` en `c = 1`: incompatibilidad de `F < Q, Q^2 < W, W^2 < F·Q, 1 < Q`, refuerzo óptimo a `0 ≤ Q` y certificado de brecha cuártica `23 ≤ W^2 - F·Q`**

*Unconditional closure of Position I `(-1, +1)` in `c = 1`: incompatibility of `F < Q, Q^2 < W, W^2 < F·Q, 1 < Q`, sharp strengthening to `0 ≤ Q`, and quartic gap certificate `23 ≤ W^2 - F·Q`*

- **Autor / Author:** Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)
- **Teorema del Índice Maestro:** `#589` (`CuadradosMagicos3x3.Nivel3.cierre_posI_mp_mp_c1`, Sección `8.10`, `FORMAL_N3/AuditoriaSeccion8_10.lean`, L11–L35)
- **Verificación formal:** Lean `4.36.0` + Mathlib (`0` errores, `0` warnings, `0 sorry`, `0 sorryAx`, sin `native_decide`, solo axiomas estándar)

---

## Español

### Resumen matemático
En el programa **MILO** para el problema del cuadrado mágico $3 \times 3$ de cuadrados estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, 8 sumas mágicas, primitividad), la Sección `8.10` (`AuditoriaSeccion8_10.lean`) cierra las combinaciones de signos de la Posición I en el régimen $c = 1$ de $N_3$.

El **Teorema `#589`** (`cierre_posI_mp_mp_c1`) cierra incondicionalmente la **Posición I $(-1, +1)$ con $(\varepsilon_p, \omega_p) = (-1, +1)$**: demuestra que para cualesquiera enteros $F, Q, W \in \mathbb{Z}$, las cuatro desigualdades
$$F < Q,\qquad Q^2 < W,\qquad W^2 < F \cdot Q,\qquad 1 < Q$$
son incompatibles (`False`), ya que encadenan la contradicción cuártica $Q^4 < W^2 < F Q < Q^2$ frente a $Q^2 < Q^4$.

El módulo verificado (`Teorema589CierrePosIMpMpVerificado.lean`) demuestra además cuatro motores estructurales:
1. **Refuerzo óptimo a $0 \le Q$ (`refuerzo_Q_no_negativo_589`):** la incompatibilidad persiste para todo $Q \ge 0$ (incluidos $Q = 0$ y $Q = 1$), mientras que en $Q = -1$ sí existe la solución entera $(-10, -1, 2)$, probando que $0 \le Q$ es el umbral entero exacto.
2. **Clasificación exacta no estricta (`caracterizacion_no_estricta_589`):** bajo $F \le Q$, $Q^2 \le W$, $W^2 \le F Q$ y $0 \le Q$, las únicas soluciones enteras posibles son $(Q = 0 \land W = 0)$ o $(Q = 1 \land F = 1 \land W = 1)$.
3. **Certificado de brecha cuártica (`certificado_brecha_cuartica_589`):** $Q^4 - Q^2 = Q^2(Q - 1)(Q + 1) \ge 12$ para todo $Q \ge 2$, y bajo $F < Q$, $Q^2 < W$, $1 < Q$ se cumple la brecha explícita $W^2 - FQ \ge Q^4 + Q^2 + Q + 1 \ge 23$ (alcanzada en $(1, 2, 5)$).
4. **Independencia estricta de las cuatro hipótesis (`necesidad_cuatro_hipotesis_589`):** cuatro testigos enteros mínimos prueban que suprimir cualquiera de las cuatro hipótesis hace satisfacible el sistema: $(-10, -1, 2)$, $(13, 2, 5)$, $(2, 3, 2)$ y $(1, 2, 5)$.

### Delimitación honesta del alcance
Este logro cierra incondicionalmente la rama Posición I $(-1, +1)$ con $(\varepsilon_p, \omega_p) = (-1, +1)$ del régimen $c = 1$ en la Sección `8.10`. **No** cierra por sí solo las demás ramas de Posición I, ni $c \ge 2$, ni el cierre global de $N_3$, ni $9/9$ con $\omega(E) \ge 4$.

---

## English

### Mathematical Summary
In the **MILO** program on the strictly positive $3 \times 3$ magic square of squares ($+z^2 > 0$, 8 magic sums, primitivity), **Theorem `#589`** (`cierre_posI_mp_mp_c1`) unconditionally closes Position I $(-1, +1)$ with $(\varepsilon_p, \omega_p) = (-1, +1)$ in regime $c = 1$: the integer inequalities $F < Q$, $Q^2 < W$, $W^2 < F Q$, $1 < Q$ are incompatible.

The verified Lake target (`Teorema589CierrePosIMpMpVerificado.lean`) proves the sharp strengthening to $0 \le Q$, full classification of the non-strict system ($Q = 0 \land W = 0$ or $Q = F = W = 1$), the explicit quartic gap certificate $W^2 - FQ \ge Q^4 + Q^2 + Q + 1 \ge 23$, and four minimal integer counterexamples proving strict independence of all four hypotheses.

### Honest Scope Delimitation
This package unconditionally closes Position I $(-1, +1)$ with $(\varepsilon_p, \omega_p) = (-1, +1)$ in $c = 1$. It does **not** by itself close other Position I branches, $c \ge 2$, global $N_3$, or the general $9/9$ problem with $\omega(E) \ge 4$.

---

## Contenido del paquete (12 archivos exactos)

| Archivo | Descripción |
| :--- | :--- |
| `Articulo_Cientifico_Teorema_589.pdf` / `.tex` | Artículo científico autocontenido (A4, 4 págs.) |
| `Demostracion_Completa_Teorema_589.pdf` / `.tex` | Demostración paso a paso completa (A4, 5 págs.) |
| `Teorema589CierrePosIMpMp.lean` | Extracto puro del Teorema `#589` (`cierre_posI_mp_mp_c1`) |
| `Teorema589CierrePosIMpMpVerificado.lean` | Refuerzo óptimo, brecha cuártica, necesidad y Teorema Maestro |
| `VERIFICACION_FINAL_LEAN.txt` | Resumen certificado de compilación y axiomas |
| `verificacion_lean_registro.txt` | Salida íntegra de compilación en serie (`EXIT_CODE = 0`) |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Configuración reproducible de Lake (`v4.36.0`) |
| `README.md` | Documentación científica bilingüe |

## Verificación reproducible (Lean 4.36.0)

```bash
export LEAN_NUM_THREADS=1
lake build Teorema589CierrePosIMpMp
lake build Teorema589CierrePosIMpMpVerificado
```
