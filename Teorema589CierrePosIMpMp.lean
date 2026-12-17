import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Teorema #589 del Índice Maestro de MILO (`cierre_posI_mp_mp_c1`)

Extracto puro del Teorema `#589`, correspondiente a la declaración pública
`cierre_posI_mp_mp_c1` en `FORMAL_N3/AuditoriaSeccion8_10.lean`
(Sección `8.10`, líneas 11–35).

Cierre incondicional de la Posición I `(-1, +1)` con `(ε_p, ω_p) = (-1, +1)` en el
régimen `c = 1` de `N3`: las desigualdades `F < Q`, `Q^2 < W`, `W^2 < F * Q` y `1 < Q`
son incompatibles en `ℤ`.

- Cero `sorry`, cero `sorryAx`, sin `native_decide`; solo axiomas estándar.
-/

namespace CuadradosMagicos3x3.Nivel3

/-- **Teorema `#589` del Índice Maestro de MILO** (`cierre_posI_mp_mp_c1`).
Cierre de Posición I `(-1, +1)` con `(ε_p, ω_p) = (-1, +1)`:
`F < Q`, `Q^2 < W`, `W^2 < F * Q`, `1 < Q` son incompatibles. -/
theorem cierre_posI_mp_mp_c1
    (F Q W : ℤ)
    (hFQ : F < Q)
    (hQ2W : Q ^ 2 < W)
    (hW2FQ : W ^ 2 < F * Q)
    (hQ : 1 < Q) :
    False := by
  have hQpos : 0 < Q := by omega
  have hQ2pos : 0 < Q ^ 2 := by
    have : Q ^ 2 = Q * Q := by ring
    rw [this]; exact Int.mul_pos hQpos hQpos
  have h1 : Q ^ 2 * Q ^ 2 < W * W := by
    have hlt1 : Q ^ 2 * Q ^ 2 < Q ^ 2 * W := Int.mul_lt_mul_of_pos_left hQ2W hQ2pos
    have hWpos : 0 < W := by linarith only [hQ2pos, hQ2W]
    have hlt2 : Q ^ 2 * W < W * W := Int.mul_lt_mul_of_pos_right hQ2W hWpos
    exact lt_trans hlt1 hlt2
  have h2 : F * Q < Q * Q := Int.mul_lt_mul_of_pos_right hFQ hQpos
  have h3 : Q ^ 4 < Q ^ 2 := by
    have hr1 : Q ^ 4 = Q ^ 2 * Q ^ 2 := by ring
    have hr2 : W ^ 2 = W * W := by ring
    have hr3 : Q ^ 2 = Q * Q := by ring
    linarith only [h1, h2, hW2FQ, hr1, hr2, hr3]
  have h4 : Q ^ 2 * 1 < Q ^ 2 * Q ^ 2 := by
    have hQ2gt1 : 1 < Q ^ 2 := by
      have : 1 * Q < Q * Q := Int.mul_lt_mul_of_pos_right hQ hQpos
      have hr : Q ^ 2 = Q * Q := by ring
      linarith only [this, hr, hQ]
    exact Int.mul_lt_mul_of_pos_left hQ2gt1 hQ2pos
  have hr4 : Q ^ 2 * Q ^ 2 = Q ^ 4 := by ring
  linarith only [h3, h4, hr4]

#print axioms cierre_posI_mp_mp_c1

end CuadradosMagicos3x3.Nivel3
