import AdS5CFT4.Perturbative.HexagonPhysicalZhukovsky
import AdS5CFT4.Perturbative.BESDHMPhaseReadout

/-! Actual DHM scalar phase on real rapidities in the shifted
Zhukovsky chart. It is a real, antisymmetric convergent charge
bilinear; no mirror-sheet continuation is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Hexagon
open Complex BES
open scoped ComplexConjugate Topology

def qc (g u : ℝ) (n : ℕ) := exteriorCharge (xp g u) (xm g u) n
def qr (g u : ℝ) (n : ℕ) := (qc g u n).re
def dterm (g u v : ℝ) (k : ℕ×ℕ) := allCoefficient g k.1 k.2*qr g u k.1*qr g v k.2
def delta (g u v : ℝ) := ∑'k:ℕ×ℕ,dterm g u v k
def sigma (g u v : ℝ) := Complex.exp (I*(delta g u v:ℂ))

theorem qc_conj (g u : ℝ) (n : ℕ) : conj (qc g u n)=qc g u n := by
  unfold qc exteriorCharge xm
  simp only [map_mul,map_sub,map_pow,map_inv₀,map_div₀,conj_I,map_add,map_natCast,map_one,starRingEnd_apply,star_star]
  rw [show star Complex.I = -Complex.I from Complex.conj_I]
  ring

theorem qc_real (g u : ℝ) (n : ℕ) : qc g u n=(qr g u n:ℂ) := by
  have H:=congrArg Complex.im (qc_conj g u n)
  rw [Complex.conj_im] at H
  apply Complex.ext
  · simp [qr]
  · simp only [ofReal_im]
    linarith

theorem exact_DHM (g ℓ u v : ℝ) (G : 0<g) :
    BES.extPhase g ℓ (xp g u) (xm g u) (xp g v) (xm g v)=(delta g u v:ℂ) := by
  have H:=actual_phase_series g ℓ (xp g u) (xm g u) (xp g v) (xm g v)
    (xp_spec g u G).1 (xm_spec g u G).1 (xp_spec g v G).1 (xm_spec g v G).1
  change HasSum (fun k:ℕ×ℕ=>(allCoefficient g k.1 k.2:ℂ)*qc g u k.1*qc g v k.2) _ at H
  simp_rw [qc_real,←Complex.ofReal_mul] at H
  change HasSum (fun k:ℕ×ℕ=>(dterm g u v k:ℂ)) _ at H
  have T:Summable (dterm g u v):=Complex.summable_ofReal.mp H.summable
  exact H.unique (Complex.hasSum_ofReal.mpr T.hasSum)

theorem qr_norm (g u : ℝ) (n : ℕ) (G : 0<g) {r : ℝ} (R : ‖xp g u‖⁻¹≤r) :
    |qr g u n|≤2*r^(n+1)/((n:ℝ)+1) := by
  have P : 0≤r := (by positivity : 0≤‖xp g u‖⁻¹).trans R
  have E : ‖qc g u n‖=|qr g u n| := by rw [qc_real,Complex.norm_real,Real.norm_eq_abs]
  rw [←E,qc,exteriorCharge,norm_mul,norm_div,norm_I,one_div]
  have H:‖(n:ℂ)+1‖=(n:ℝ)+1 := by
    rw [←Complex.ofReal_one,←Complex.ofReal_natCast,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [H,div_eq_mul_inv,mul_comm (2*r^(n+1))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ‖((xp g u)⁻¹)^(n+1)‖+‖((xm g u)⁻¹)^(n+1)‖ := norm_sub_le _ _
    _ = 2*(‖xp g u‖⁻¹)^(n+1) := by simp [xm,norm_pow,norm_inv]; ring
    _ ≤ 2*r^(n+1) := by gcongr

theorem dterm_bound (g u v : ℝ) (k : ℕ×ℕ) (G : 0<g) {r : ℝ}
    (U : ‖xp g u‖⁻¹≤r) (V : ‖xp g v‖⁻¹≤r) :
    ‖dterm g u v k‖≤32*g^2*zeta 2*(r^(k.1+1)*r^(k.2+1)) := by
  have Z:0≤zeta 2:=(zetaPos (by decide)).le
  have P : 0≤r := (by positivity : 0≤‖xp g u‖⁻¹).trans U
  unfold dterm
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  calc
    _ ≤ (8*g^2*((k.1:ℝ)+1)*((k.2:ℝ)+1)*zeta 2)*
      (2*r^(k.1+1)/((k.1:ℝ)+1))*(2*r^(k.2+1)/((k.2:ℝ)+1)) := by
      exact mul_le_mul (mul_le_mul (allCoefficient_bound _ _ _) (qr_norm _ _ _ G U)
        (abs_nonneg _) (by positivity)) (qr_norm _ _ _ G V) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp <;>ring

theorem dterm_summable (g u v : ℝ) (G : 0<g) : Summable (dterm g u v) := by
  have H:=actual_phase_series g 0 (xp g u) (xm g u) (xp g v) (xm g v)
    (xp_spec g u G).1 (xm_spec g u G).1 (xp_spec g v G).1 (xm_spec g v G).1
  change HasSum (fun k:ℕ×ℕ=>(allCoefficient g k.1 k.2:ℂ)*qc g u k.1*qc g v k.2) _ at H
  simp_rw [qc_real,←Complex.ofReal_mul] at H
  exact Complex.summable_ofReal.mp H.summable

theorem delta_exchange (g u v : ℝ) :
    delta g v u = -delta g u v := by
  unfold delta
  rw [←(Equiv.prodComm ℕ ℕ).tsum_eq (dterm g v u)]
  rw [←tsum_neg]
  apply tsum_congr
  intro k
  rcases k with ⟨n,m⟩
  simp only [dterm,Equiv.prodComm_apply,Prod.fst,Prod.snd,Prod.swap]
  rw [coeff_anti]
  ring

theorem sigma_diag (g u : ℝ) : sigma g u u=1 := by
  have H:delta g u u=0:=by linarith [delta_exchange g u u]
  simp [sigma,H]

theorem sigma_norm (g u v : ℝ) : ‖sigma g u v‖=1 := by
  unfold sigma
  rw [mul_comm,Complex.norm_exp_ofReal_mul_I]

#print axioms exact_DHM
#print axioms dterm_bound
#print axioms delta_exchange
end AdS5CFT4.Perturbative.Hexagon
