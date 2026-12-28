import AdS5CFT4.Perturbative.SU2BMNFirstMomentum
import AdS5CFT4.Perturbative.SL2LongChainEnergyRemainder

/-! Physical SU2 two-sphere-impurity first finite J term at
g=J/ell and fixed BMN lambda'. The sine remainder is smaller
than 1/J uniformly on the actual bounded scaled root chart. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real BES MagnonRep Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem bmn_energy_sq(p:ℝ): bmnEnergy p^2=1+4*p^2:=by
  unfold bmnEnergy
  exact sq_sqrt (by positivity)

theorem bmn_energy_ge_one(p:ℝ):1≤bmnEnergy p:=by
  unfold bmnEnergy
  exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg p])

theorem actual_scaled_radical_defect{g P:ℝ}(G:0<g)(P0:0≤P):
    0≤bmnEnergy P-energy g (P/g) ∧
    bmnEnergy P-energy g (P/g)≤P^4/(3*g^2):=by
  let A:=bmnEnergy P
  let B:=energy g (P/g)
  have D:=sin_square_defect (P/g) (div_nonneg P0 G.le)
  have A1:1≤A:=bmn_energy_ge_one P
  have B1:1≤B:=energy_ge_one _ _
  have Q:A^2-B^2=16*g^2*((P/g/2)^2-sin (P/g/2)^2):=by
    rw [show A^2=1+4*P^2 from bmn_energy_sq P]
    rw [show B^2=1+16*g^2*sin (P/g/2)^2 by unfold B energy;exact sq_sqrt (by positivity)]
    field_simp [G.ne'] <;>ring
  have R:0≤A^2-B^2:=by rw [Q];exact mul_nonneg (by positivity) D.1
  have S:A^2-B^2≤P^4/(3*g^2):=by
    rw [Q]
    calc
      _≤16*g^2*((P/g)^4/48):=mul_le_mul_of_nonneg_left D.2 (by positivity)
      _=_:=by field_simp [G.ne'] <;>ring
  have T:0≤A-B:=by nlinarith [sq_nonneg (A+B)]
  have U:0≤(A-B)*(A+B-1):=mul_nonneg T (by linarith)
  exact ⟨T,by nlinarith [U,S]⟩

theorem actual_sphere_radical_remainder{ell K:ℝ}{n:ℕ}{P:ℕ→ℝ}(E:0<ell)
    (B:∀ᶠ J in atTop,sphereBMNRoot ell J n K (P J)):
    Tendsto (fun J:ℕ=>(J:ℝ)*(bmnEnergy (P J)-energy (sphereBMNg ell J) (P J/sphereBMNg ell J)))
      atTop (𝓝 0):=by
  let g:=sphereBMNg ell
  have G:=sphereBMNg_top E
  have T:Tendsto (fun J:ℕ=> (ell*K^4/3)*(g J)⁻¹) atTop (𝓝 0):=by
    simpa only [mul_zero,Function.comp_def] using ((tendsto_inv_atTop_zero).comp G).const_mul (ell*K^4/3)
  apply squeeze_zero' _ _ T
  · filter_upwards [B,eventually_gt_atTop (0:ℕ)] with J H J0
    have gp:0<g J:=div_pos (Nat.cast_pos.mpr J0) E
    exact mul_nonneg (Nat.cast_nonneg J) (actual_scaled_radical_defect gp H.1.1.le).1
  · filter_upwards [B,eventually_gt_atTop (0:ℕ)] with J H J0
    have gp:0<g J:=div_pos (Nat.cast_pos.mpr J0) E
    have HG:g J*ell=(J:ℝ):=sphere_bmn_scale_identity E J
    change (J:ℝ)*(bmnEnergy (P J)-energy (g J) (P J/g J))≤ell*K^4/3*(g J)⁻¹
    calc
      _≤(J:ℝ)*((P J)^4/(3*(g J)^2)):=mul_le_mul_of_nonneg_left
        (actual_scaled_radical_defect gp H.1.1.le).2 (Nat.cast_nonneg J)
      _=(ell*(P J)^4/3)*(g J)⁻¹:=by rw [←HG];field_simp [gp.ne'] <;>ring
      _≤_:=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ H.1.1.le H.1.2 4) E.le) (by norm_num))
        (by positivity)

theorem bmn_energy_difference(p q:ℝ):
 bmnEnergy p-bmnEnergy q=(p-q)*(4*(p+q)/(bmnEnergy p+bmnEnergy q)):=by
  have K:0<bmnEnergy p+bmnEnergy q:=by linarith [bmn_energy_ge_one p,bmn_energy_ge_one q]
  field_simp [K.ne']
  nlinarith [bmn_energy_sq p,bmn_energy_sq q]

theorem actual_sphere_BMN_energy_first{ell K:ℝ}{n:ℕ}{P:ℕ→ℝ}(E:0<ell)(N:0<n)
    (B:∀ᶠ J in atTop,sphereBMNRoot ell J n K (P J)):
    Tendsto (fun J:ℕ=>(J:ℝ)*(2*energy (sphereBMNg ell J) (P J/sphereBMNg ell J)-
        2*bmnEnergy (sphereBMNP ell n))) atTop (𝓝 (-8*(sphereBMNP ell n)^2)):=by
  let p:=sphereBMNP ell n
  have PL:=actual_sphere_BMN_P_limit E B
  have EC:Continuous bmnEnergy:=by unfold bmnEnergy;fun_prop
  have EL:=EC.continuousAt.tendsto.comp PL
  have E1:0<bmnEnergy p:=by linarith [bmn_energy_ge_one p]
  have C:=((PL.add_const p).const_mul 4).div (EL.add_const (bmnEnergy p)) (by linarith : bmnEnergy p+bmnEnergy p≠0)
  have T:=(actual_sphere_BMN_P_first E N B).mul C
  change Tendsto _ atTop (𝓝 (-p*bmnEnergy p*(4*(p+p)/(bmnEnergy p+bmnEnergy p)))) at T
  rw [show -p*bmnEnergy p*(4*(p+p)/(bmnEnergy p+bmnEnergy p))= -4*p^2 by
    field_simp [E1.ne'] <;>ring] at T
  have S:Tendsto (fun J:ℕ=>(J:ℝ)*(bmnEnergy (P J)-bmnEnergy p)) atTop (𝓝 (-4*p^2)):=by
    apply T.congr
    intro J
    change ((J:ℝ)*(P J-p))*(4*(P J+p)/(bmnEnergy (P J)+bmnEnergy p))=
      (J:ℝ)*(bmnEnergy (P J)-bmnEnergy p)
    rw [bmn_energy_difference (P J) p]
    ring
  have R:=(S.sub (actual_sphere_radical_remainder E B)).const_mul 2
  rw [sub_zero,show 2*(-4*p^2)= -8*p^2 by ring] at R
  apply R.congr
  intro J
  change 2*((J:ℝ)*(bmnEnergy (P J)-bmnEnergy p)-(J:ℝ)*
    (bmnEnergy (P J)-energy (sphereBMNg ell J) (P J/sphereBMNg ell J)))=_
  ring

def sphereLambdaPrime (ell:ℝ):ℝ:=16*Real.pi^2/ell^2

theorem actual_sphere_BMN_physical_first{ell K:ℝ}{n:ℕ}{P:ℕ→ℝ}(E:0<ell)(N:0<n)
    (B:∀ᶠ J in atTop,sphereBMNRoot ell J n K (P J)):
    Tendsto (fun J:ℕ=>(J:ℝ)*(2*energy (sphereBMNg ell J) (P J/sphereBMNg ell J)-
        2*bmnEnergy (sphereBMNP ell n))) atTop (𝓝 (-2*sphereLambdaPrime ell*(n:ℝ)^2)):=by
  rw [show -2*sphereLambdaPrime ell*(n:ℝ)^2= -8*(sphereBMNP ell n)^2 by
    unfold sphereLambdaPrime sphereBMNP;ring]
  exact actual_sphere_BMN_energy_first E N B

#print axioms actual_scaled_radical_defect
#print axioms actual_sphere_BMN_physical_first
end AdS5CFT4.Perturbative.BetheFiniteG
