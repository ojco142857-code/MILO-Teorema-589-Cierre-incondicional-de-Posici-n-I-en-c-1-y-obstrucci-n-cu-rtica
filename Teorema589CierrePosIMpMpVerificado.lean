import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Teorema589CierrePosIMpMp

/-!
# Verificación estructural, refuerzo óptimo y necesidad del Teorema #589 (`cierre_posI_mp_mp_c1`)

Objetivo Lake autocontenido para el **Logro `#37` — Teorema `#589`** de MILO
(`FORMAL_N3/AuditoriaSeccion8_10.lean`, Sección `8.10`, líneas 11–35).

Reexporta `CuadradosMagicos3x3.Nivel3.cierre_posI_mp_mp_c1` y certifica cinco
motores estructurales en Lean 4.36.0 + Mathlib:

1. `refuerzo_Q_no_negativo_589`: refuerzo óptimo del umbral `1 < Q` a `0 ≤ Q`:
   para cualesquiera `F, Q, W : ℤ` con `0 ≤ Q`, las desigualdades `F < Q`, `Q^2 < W`,
   `W^2 < F * Q` son incompatibles (incluyendo `Q = 0` y `Q = 1`), mientras que en
   `Q = -1` sí existe la solución `(-10, -1, 2)`.
2. `caracterizacion_no_estricta_589`: bajo desigualdades no estrictas `F ≤ Q`, `Q^2 ≤ W`,
   `W^2 ≤ F * Q` con `0 ≤ Q`, necesariamente `(Q = 0 ∧ W = 0) ∨ (Q = 1 ∧ F = 1 ∧ W = 1)`.
3. `certificado_brecha_cuartica_589`: identidades polinómicas de brecha positiva:
   `Q^4 - Q^2 = Q^2 * (Q - 1) * (Q + 1)` (con `12 ≤ Q^4 - Q^2` para `2 ≤ Q`), y bajo
   `F < Q`, `Q^2 < W`, `1 < Q`, la brecha exacta `23 ≤ W^2 - F * Q` (`Q^4 + Q^2 + Q + 1 ≤ W^2 - F * Q`).
4. `necesidad_cuatro_hipotesis_589`: cuatro contraejemplos enteros mínimos probando la
   independencia estricta de cada una de las cuatro hipótesis del Teorema `#589`:
   - sin `1 < Q` (`Q < 0`): `(-10, -1, 2)`;
   - sin `F < Q`: `(13, 2, 5)`;
   - sin `Q^2 < W`: `(2, 3, 2)`;
   - sin `W^2 < F * Q`: `(1, 2, 5)`.
5. `teorema_maestro_589_posI_mp_mp_c1`: síntesis maestra del Logro `#37`.
-/

namespace MILO.Logro37.Teorema589

open CuadradosMagicos3x3.Nivel3

private lemma sq_nonneg_int (x : ℤ) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by ring
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Motor 1: Refuerzo óptimo del Teorema `#589` a `0 ≤ Q` (incluyendo `Q = 0` y `Q = 1`). -/
theorem refuerzo_Q_no_negativo_589 (F Q W : ℤ)
    (hFQ : F < Q) (hQ2W : Q ^ 2 < W) (hW2FQ : W ^ 2 < F * Q) (hQ0 : 0 ≤ Q) :
    False := by
  by_cases hQgt1 : 1 < Q
  · exact cierre_posI_mp_mp_c1 F Q W hFQ hQ2W hW2FQ hQgt1
  · have hQ01 : Q = 0 ∨ Q = 1 := by omega
    rcases hQ01 with rfl | rfl
    · have hW2 : 0 ≤ W ^ 2 := sq_nonneg_int W
      linarith
    · have hW2 : 0 ≤ W ^ 2 := sq_nonneg_int W
      linarith

/-- Motor 2: Clasificación exacta bajo desigualdades no estrictas `F ≤ Q`, `Q^2 ≤ W`,
`W^2 ≤ F * Q` con `0 ≤ Q`. -/
theorem caracterizacion_no_estricta_589 (F Q W : ℤ)
    (hFQ : F ≤ Q) (hQ2W : Q ^ 2 ≤ W) (hW2FQ : W ^ 2 ≤ F * Q) (hQ0 : 0 ≤ Q) :
    (Q = 0 ∧ W = 0) ∨ (Q = 1 ∧ F = 1 ∧ W = 1) := by
  by_cases hQgt1 : 1 < Q
  · exfalso
    have hQpos : 0 < Q := by omega
    have hQ2pos : 0 < Q ^ 2 := by
      have : Q ^ 2 = Q * Q := by ring
      rw [this]; exact Int.mul_pos hQpos hQpos
    have hWpos : 0 < W := by linarith only [hQ2pos, hQ2W]
    have h1 : Q ^ 2 * Q ^ 2 ≤ W * W := by
      have hle1 : Q ^ 2 * Q ^ 2 ≤ Q ^ 2 * W := Int.mul_le_mul_of_nonneg_left hQ2W (le_of_lt hQ2pos)
      have hle2 : Q ^ 2 * W ≤ W * W := Int.mul_le_mul_of_nonneg_right hQ2W (le_of_lt hWpos)
      exact le_trans hle1 hle2
    have h2 : F * Q ≤ Q * Q := Int.mul_le_mul_of_nonneg_right hFQ (le_of_lt hQpos)
    have h3 : Q ^ 4 ≤ Q ^ 2 := by
      have hr1 : Q ^ 4 = Q ^ 2 * Q ^ 2 := by ring
      have hr2 : W ^ 2 = W * W := by ring
      have hr3 : Q ^ 2 = Q * Q := by ring
      linarith only [h1, h2, hW2FQ, hr1, hr2, hr3]
    have h4 : Q ^ 2 < Q ^ 4 := by
      have hQ2gt1 : 1 < Q ^ 2 := by
        have : 1 * Q < Q * Q := Int.mul_lt_mul_of_pos_right hQgt1 hQpos
        have hr : Q ^ 2 = Q * Q := by ring
        linarith only [this, hr, hQgt1]
      have hlt : Q ^ 2 * 1 < Q ^ 2 * Q ^ 2 := Int.mul_lt_mul_of_pos_left hQ2gt1 hQ2pos
      have hr4 : Q ^ 2 * Q ^ 2 = Q ^ 4 := by ring
      linarith only [hlt, hr4]
    linarith only [h3, h4]
  · have hQ01 : Q = 0 ∨ Q = 1 := by omega
    rcases hQ01 with rfl | rfl
    · left
      have hW0 : W ^ 2 ≤ 0 := by linarith
      have hW2 : 0 ≤ W ^ 2 := sq_nonneg_int W
      have hWeq : W * W = 0 := by
        have : W ^ 2 = W * W := by ring
        linarith
      exact ⟨rfl, Int.mul_eq_zero.mp hWeq |>.elim id id⟩
    · right
      have hWge1 : 1 ≤ W := by linarith
      have hW2geW : W ≤ W ^ 2 := by
        have : 1 * W ≤ W * W := Int.mul_le_mul_of_nonneg_right hWge1 (by omega)
        have hr : W ^ 2 = W * W := by ring
        linarith
      have hFge1 : 1 ≤ F := by linarith
      have hFeq : F = 1 := by omega
      have hWeq : W = 1 := by linarith
      exact ⟨rfl, hFeq, hWeq⟩

/-- Motor 3: Certificado polinómico de brecha cuártica positiva y cota mínima `23 ≤ W^2 - F * Q`. -/
theorem certificado_brecha_cuartica_589 :
    (∀ Q : ℤ, Q ^ 4 - Q ^ 2 = Q ^ 2 * (Q - 1) * (Q + 1)) ∧
    (∀ Q : ℤ, 2 ≤ Q → 12 ≤ Q ^ 4 - Q ^ 2) ∧
    (∀ F Q W : ℤ, F < Q → Q ^ 2 < W → 1 < Q →
      Q ^ 4 + Q ^ 2 + Q + 1 ≤ W ^ 2 - F * Q ∧ 23 ≤ W ^ 2 - F * Q) := by
  refine ⟨fun Q => by ring, ?_, ?_⟩
  · intro Q hQ
    have h1 : 4 ≤ Q ^ 2 := by
      have : 2 * 2 ≤ Q * Q := Int.mul_le_mul hQ hQ (by omega) (by omega)
      have hr : Q ^ 2 = Q * Q := by ring
      linarith
    have h2 : 3 ≤ (Q - 1) * (Q + 1) := by
      have : 1 * 3 ≤ (Q - 1) * (Q + 1) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      linarith
    have h3 : 4 * 3 ≤ Q ^ 2 * ((Q - 1) * (Q + 1)) :=
      Int.mul_le_mul h1 h2 (by omega) (by omega)
    have hr : Q ^ 4 - Q ^ 2 = Q ^ 2 * ((Q - 1) * (Q + 1)) := by ring
    linarith
  · intro F Q W hFQ hQ2W hQ
    have hF1 : F ≤ Q - 1 := by omega
    have hW1 : Q ^ 2 + 1 ≤ W := by omega
    have hQpos : 0 < Q := by omega
    have hQ2pos : 0 < Q ^ 2 + 1 := by
      have := sq_nonneg_int Q; omega
    have hW2 : (Q ^ 2 + 1) ^ 2 ≤ W ^ 2 := by
      have : (Q ^ 2 + 1) * (Q ^ 2 + 1) ≤ W * W :=
        Int.mul_le_mul hW1 hW1 (le_of_lt hQ2pos) (by linarith)
      have hr1 : (Q ^ 2 + 1) ^ 2 = (Q ^ 2 + 1) * (Q ^ 2 + 1) := by ring
      have hr2 : W ^ 2 = W * W := by ring
      linarith
    have hFQm : F * Q ≤ (Q - 1) * Q := Int.mul_le_mul_of_nonneg_right hF1 (le_of_lt hQpos)
    have hgap : Q ^ 4 + Q ^ 2 + Q + 1 ≤ W ^ 2 - F * Q := by
      have hr : (Q ^ 2 + 1) ^ 2 - (Q - 1) * Q = Q ^ 4 + Q ^ 2 + Q + 1 := by ring
      linarith
    have hQ2ge4 : 4 ≤ Q ^ 2 := by
      have : 2 * 2 ≤ Q * Q := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have hr : Q ^ 2 = Q * Q := by ring
      linarith
    have hQ4ge16 : 16 ≤ Q ^ 4 := by
      have : 4 * 4 ≤ Q ^ 2 * Q ^ 2 := Int.mul_le_mul hQ2ge4 hQ2ge4 (by omega) (by omega)
      have hr : Q ^ 4 = Q ^ 2 * Q ^ 2 := by ring
      linarith
    exact ⟨hgap, by linarith⟩

/-- Motor 4: Independencia estricta de las cuatro hipótesis del Teorema `#589` mediante
cuatro testigos enteros mínimos. -/
theorem necesidad_cuatro_hipotesis_589 :
    ((-10 : ℤ) < -1 ∧ (-1 : ℤ) ^ 2 < 2 ∧ (2 : ℤ) ^ 2 < (-10) * (-1) ∧ ¬((1 : ℤ) < -1)) ∧
    (¬((13 : ℤ) < 2) ∧ (2 : ℤ) ^ 2 < 5 ∧ (5 : ℤ) ^ 2 < 13 * 2 ∧ (1 : ℤ) < 2) ∧
    ((2 : ℤ) < 3 ∧ ¬((3 : ℤ) ^ 2 < 2) ∧ (2 : ℤ) ^ 2 < 2 * 3 ∧ (1 : ℤ) < 3) ∧
    ((1 : ℤ) < 2 ∧ (2 : ℤ) ^ 2 < 5 ∧ ¬((5 : ℤ) ^ 2 < 1 * 2) ∧ (1 : ℤ) < 2) := by
  decide

/-- **Teorema Maestro del Logro `#37` (Teorema `#589` de MILO).** -/
theorem teorema_maestro_589_posI_mp_mp_c1 :
    (∀ F Q W : ℤ, F < Q → Q ^ 2 < W → W ^ 2 < F * Q → 1 < Q → False) ∧
    (∀ F Q W : ℤ, F < Q → Q ^ 2 < W → W ^ 2 < F * Q → 0 ≤ Q → False) ∧
    (∀ F Q W : ℤ, F ≤ Q → Q ^ 2 ≤ W → W ^ 2 ≤ F * Q → 0 ≤ Q →
      (Q = 0 ∧ W = 0) ∨ (Q = 1 ∧ F = 1 ∧ W = 1)) ∧
    (∀ F Q W : ℤ, F < Q → Q ^ 2 < W → 1 < Q → 23 ≤ W ^ 2 - F * Q) := by
  refine ⟨cierre_posI_mp_mp_c1, refuerzo_Q_no_negativo_589, caracterizacion_no_estricta_589, ?_⟩
  intro F Q W hFQ hQ2W hQ
  exact (certificado_brecha_cuartica_589.2.2 F Q W hFQ hQ2W hQ).2

#print axioms CuadradosMagicos3x3.Nivel3.cierre_posI_mp_mp_c1
#print axioms refuerzo_Q_no_negativo_589
#print axioms caracterizacion_no_estricta_589
#print axioms certificado_brecha_cuartica_589
#print axioms necesidad_cuatro_hipotesis_589
#print axioms teorema_maestro_589_posI_mp_mp_c1

end MILO.Logro37.Teorema589
