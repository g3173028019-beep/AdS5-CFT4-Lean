import AdS5CFT4.Gauge.MagneticBTZGeometry

/-! # Brown–Henneaux central charge from the actual chiral metric variation
The chiral Bañados family is in Fefferman–Graham gauge
ds²=ℓ²[(dz²−dx⁺dx⁻)/z²+P(x⁺)dx⁺²]. The full residual-vector Lie
derivative preserves every other component. The measured Brown–York
stress transforms with anomalous −(c/24π)ε‴, fixing c without inserting
the Brown–Henneaux formula by hand. No microscopic gravity-state count. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticBTZ.BH
open Matrix Real
open scoped BigOperators
abbrev D:=Fin 3
abbrev L2:=Fin 2
def bmetric (ℓ z P:ℝ):Matrix D D ℝ:=!![ℓ^2/z^2,0,0;0,ℓ^2*P,-ℓ^2/(2*z^2);0,-ℓ^2/(2*z^2),0]
def dmet (ℓ z P':ℝ) (k:D):Matrix D D ℝ:=![
  !![-2*ℓ^2/z^3,0,0;0,0,ℓ^2/z^3;0,ℓ^2/z^3,0],
  !![0,0,0;0,ℓ^2*P',0;0,0,0],0] k
def ξ (z e d dd:ℝ):D→ℝ:=![z*d/2,e,z^2*dd/2]
def dξ (z d dd ddd:ℝ):Matrix D D ℝ:=!![d/2,0,z*dd;z*dd/2,d,z^2*ddd/2;0,0,0]
def lie (ℓ z P dP e d dd ddd:ℝ) (i j:D):=∑k:D,
  (ξ z e d dd k*dmet ℓ z dP k i j+dξ z d dd ddd i k*bmetric ℓ z P k j+dξ z d dd ddd j k*bmetric ℓ z P i k)
theorem lie_metric {ℓ z:ℝ} (pz:0<z) (P dP e d dd ddd:ℝ) (i j:D):
    lie ℓ z P dP e d dd ddd i j=
      if i=1 ∧ j=1 then ℓ^2*(e*dP+2*d*P-ddd/2) else 0:=by
  fin_cases i <;>fin_cases j <;>norm_num [lie,ξ,dmet,dξ,bmetric,Fin.sum_univ_three] <;>field_simp [pz.ne'] <;>ring
private theorem dz (ℓ:ℝ) {z:ℝ} (pz:0<z):
    HasDerivAt (fun t:ℝ=>ℓ^2/t^2) (-2*ℓ^2/z^3) z:=by
  apply ((hasDerivAt_const z (ℓ^2)).fun_div ((hasDerivAt_id' z).pow 2) (pow_ne_zero _ pz.ne')).congr_deriv
  simp only [Pi.pow_apply];field_simp [pz.ne'] <;>ring
theorem metric_jets {ℓ z x:ℝ} (pz:0<z) {P:ℝ→ℝ} {p':ℝ} (h:HasDerivAt P p' x) (i j:D):
    HasDerivAt (fun t:ℝ=>bmetric ℓ t (P x) i j) (dmet ℓ z p' 0 i j) z ∧
    HasDerivAt (fun t:ℝ=>bmetric ℓ z (P t) i j) (dmet ℓ z p' 1 i j) x:=by
  have B:HasDerivAt (fun t:ℝ=> -ℓ^2/(2*t^2)) (ℓ^2/z^3) z:=by
    convert ((dz ℓ pz).neg.div_const 2) using 1 <;>first | funext t;simp only [Pi.neg_apply];ring | ring
  fin_cases i <;>fin_cases j <;>norm_num [bmetric,dmet] <;>constructor <;>
    first | exact dz ℓ pz | simpa only [neg_mul] using dz ℓ pz | exact B | exact h.const_mul (ℓ^2) | apply hasDerivAt_const

theorem diff_jets {z x:ℝ} {E D1 D2:ℝ→ℝ} {D3:ℝ} (h1:HasDerivAt E (D1 x) x)
    (h2:HasDerivAt D1 (D2 x) x) (h3:HasDerivAt D2 D3 x) (j:D):
    HasDerivAt (fun u=>ξ u (E x) (D1 x) (D2 x) j) (dξ z (D1 x) (D2 x) D3 0 j) z ∧
    HasDerivAt (fun t=>ξ z (E t) (D1 t) (D2 t) j) (dξ z (D1 x) (D2 x) D3 1 j) x:=by
  fin_cases j <;>norm_num [ξ,dξ]
  · exact ⟨by simpa using ((hasDerivAt_id' z).mul_const (D1 x)).div_const 2,
        (h2.const_mul z).div_const 2⟩
  · exact ⟨hasDerivAt_const _ _,h1⟩
  · constructor
    · apply ((((hasDerivAt_id' z).pow 2).mul_const (D2 x)).div_const 2).congr_deriv;ring
    · exact (h3.const_mul (z^2)).div_const 2

def γ (ℓ z P:ℝ):Matrix L2 L2 ℝ:=!![ℓ^2*P,-ℓ^2/(2*z^2);-ℓ^2/(2*z^2),0]
def γi (ℓ z P:ℝ):Matrix L2 L2 ℝ:=!![0,-2*z^2/ℓ^2;-2*z^2/ℓ^2,-4*P*z^4/ℓ^2]
def extrinsic (ℓ z P:ℝ) (i j:L2):= -z/(2*ℓ)*deriv (fun t=>γ ℓ t P i j) z
def traceK (ℓ z P:ℝ):=∑i:L2,∑j:L2,γi ℓ z P i j*extrinsic ℓ z P i j
def stress (ℓ z G P:ℝ) (i j:L2):=((traceK ℓ z P-1/ℓ)*γ ℓ z P i j-extrinsic ℓ z P i j)/(8*Real.pi*G)
theorem true_stress {ℓ z:ℝ} (pr:0<ℓ) (pz:0<z) (G P:ℝ):
    γi ℓ z P*γ ℓ z P=1 ∧ (∀ i j:L2,stress ℓ z G P i j=if i=0 ∧ j=0 then ℓ*P/(8*Real.pi*G) else 0):=by
  have b:HasDerivAt (fun t:ℝ=> -ℓ^2/(2*t^2)) (ℓ^2/z^3) z:=by
    convert ((dz ℓ pz).neg.div_const 2) using 1 <;>first | funext t;simp only [Pi.neg_apply];ring | ring
  have K (i j:L2):extrinsic ℓ z P i j = if i=j then 0 else -ℓ/(2*z^2):=by
    fin_cases i <;>fin_cases j <;> norm_num [extrinsic,γ,b.deriv] <;>field_simp [pr.ne',pz.ne'] <;>ring
  constructor
  · ext i j;fin_cases i <;>fin_cases j <;>norm_num [γi,γ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>field_simp [pr.ne',pz.ne'] <;>ring
  · intro i j;fin_cases i <;>fin_cases j <;>norm_num [stress,traceK,K,γ,γi,Fin.sum_univ_two] <;>field_simp [pr.ne',pz.ne'] <;>ring <;> simp

def central (ℓ G:ℝ):=3*ℓ/(2*G)
theorem central_iff {ℓ z G:ℝ} (pr:0<ℓ) (pz:0<z) (hG:0<G) (c:ℝ):
    (∀ P dP e d t:ℝ,stress ℓ z G (e*dP+2*d*P-t/2) 0 0=
      e*stress ℓ z G dP 0 0+2*d*stress ℓ z G P 0 0-c*t/(24*Real.pi)) ↔ c=central ℓ G:=by
  have S (P:ℝ):stress ℓ z G P 0 0=ℓ*P/(8*Real.pi*G):=by simpa using (true_stress pr pz G P).2 0 0
  simp_rw [S];unfold central
  constructor
  · intro H;have e:=H 0 0 0 0 1;field_simp [hG.ne',Real.pi_ne_zero] at e ⊢;nlinarith
  · rintro rfl P dP e d t;field_simp [hG.ne',Real.pi_ne_zero] <;>ring
#print axioms lie_metric
#print axioms metric_jets
#print axioms diff_jets
#print axioms true_stress
#print axioms central_iff
end AdS5CFT4.Gauge.MagneticBTZ.BH
