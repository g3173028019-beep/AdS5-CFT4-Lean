import AdS5CFT4.Gauge.STULongUVGrowthEnergy
import AdS5CFT4.Gauge.STULongUVOperator
import AdS5CFT4.Gauge.FuchsTaylorPrimitive
/-! Genuine polynomial bound at the singular physical UV
endpoint. No normalizable/ingoing theorem is assumed here.
The exact residue basis has a controllably small nilpotent
part; the true analytic operator remainder is O(t). -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
open AdS5CFT4.Gauge.FuchsTaylor
theorem actual_uv_remainder(Q:Charge)(h:ℝ){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0):
    ∃B:ℝ→(State15→L[ℂ]State15),∃K δ:ℝ,0<K∧0<δ∧
      ∀ t:ℝ, 0 < t → t < δ →uvRankOperator Q h s (k:ℂ) t=uvRankOperator Q h s (k:ℂ) 0+t • B t∧‖B t‖≤K:=by
  obtain ⟨B,BA,δ,dp,E⟩:=analytic_divided_difference (uv_operator_analytic Q h hs hk)
  obtain ⟨ρ,rp,F⟩:=Metric.continuousAt_iff.mp BA.continuousAt 1 (by norm_num)
  refine ⟨B,‖B 0‖+1,min δ ρ,by positivity,lt_min dp rp,?_⟩
  intro t tp H
  have T:‖t‖<δ:=by rw [Real.norm_eq_abs,abs_of_pos tp];exact H.trans_le (min_le_left ..)
  have R:dist t 0<ρ:=by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos tp];exact H.trans_le (min_le_right ..)
  have V:=F R
  rw [dist_eq_norm] at V
  refine ⟨by simpa only [zero_add] using E t T,?_⟩
  have G:=norm_add_le (B t-B 0) (B 0)
  rw [sub_add_cancel] at G
  linarith
theorem uv_growth_from_energy{z:ℝ→State15}{δ:ℝ}(dp:0<δ)
    (M:MonotoneOn (fun t=>t*uvEnergy (z t)) (Ioo 0 δ)):
    ∃C:ℝ,0<C∧∀ t:ℝ, 0 < t → t < δ/2 →‖z t‖≤C/sqrt t:=by
  let B:=δ/2*uvEnergy (z (δ/2))
  have B0:0≤B:=mul_nonneg (by positivity) (uv_energy_nonneg _)
  refine ⟨sqrt B+1,by positivity,?_⟩
  intro t tp ht
  have H:t*uvEnergy (z t)≤B:=M ⟨tp,by linarith⟩ ⟨by positivity,by linarith⟩ ht.le
  have S:(sqrt t*‖z t‖)^2≤B:=by rw [mul_pow,sq_sqrt tp.le];exact (mul_le_mul_of_nonneg_left (uv_energy_norm _) tp.le).trans H
  have T:sqrt t*‖z t‖≤sqrt B:=by
    nlinarith [sq_sqrt B0,sqrt_nonneg B,mul_nonneg (sqrt_nonneg t) (norm_nonneg (z t))]
  apply (le_div_iff₀ (sqrt_pos.mpr tp)).mpr
  linarith
theorem actual_uv_power_bound{Q:Charge}{h:ℝ}(hp:0<h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    {δ0:ℝ}(dp:0<δ0)(y:ℝ→State15)
    (J:∀t∈Ioo 0 δ0,HasDerivAt y ((t⁻¹:ℝ) • uvRankOperator Q h s (k:ℂ) t (y t)) t):
    ∃C δ:ℝ,0<C∧0<δ∧δ≤δ0∧∀ t:ℝ, 0 < t → t < δ →‖y t‖≤C/sqrt t:=by
  obtain ⟨B,K,ρ,Kp,ρp,AB⟩:=actual_uv_remainder Q h hs hk
  let p:=Complex.I*(k:ℂ)
  let Λ:=uvNilC s p
  let ε:ℝ:=1/(120*(‖Λ‖+1))
  have ep:0<ε:=by unfold ε;positivity
  have e0:(ε:ℂ)≠0:=ofReal_ne_zero.mpr ep.ne'
  let S:=uvBasisC s p (ε:ℂ)
  let I:=uvBasisInvC s p (ε:ℂ)
  let z:=fun t=>S (y t)
  let Z:=fun t=> (ε:ℂ) • Λ (z t)+(t:ℝ) • S (B t (y t))
  let L:=‖S‖*K*‖I‖
  let η:=min δ0 (min ρ (1/(120*(L+1))))
  have L0:0≤L:=by unfold L;positivity
  have ηp:0<η:=lt_min dp (lt_min ρp (by positivity))
  have H0(t:ℝ)(ht:t∈Ioo 0 η):t∈Ioo 0 δ0:=⟨ht.1,ht.2.trans_le (min_le_left ..)⟩
  have Hρ(t:ℝ)(ht:t∈Ioo 0 η):t<ρ:=ht.2.trans_le ((min_le_right ..).trans (min_le_left ..))
  have EY(t:ℝ):I (z t)=y t:=uv_basis_left s p (ε:ℂ) e0 (y t)
  have YB(t:ℝ):‖y t‖≤‖I‖*‖z t‖:=by rw [←EY t];exact I.le_opNorm _
  have D(t:ℝ)(ht:t∈Ioo 0 η):HasDerivAt z ((t⁻¹:ℝ) • (uvDiag (z t)+Z t)) t:=by
    let R:=S.restrictScalars ℝ
    have F:=R.hasFDerivAt.comp_hasDerivAt t (J t (H0 t ht))
    apply F.congr_deriv
    rw [map_smul]
    congr 1
    change S (uvRankOperator Q h s (k:ℂ) t (y t))=_
    rw [(AB t ht.1 (Hρ t ht)).1]
    change S (uvRankOperator Q h s (k:ℂ) 0 (y t)+t • B t (y t))=_
    rw [map_add]
    have E:S (uvRankOperator Q h s (k:ℂ) 0 (y t))=uvDiag (z t)+(ε:ℂ) • Λ (z t):=by
      rw [actual_uv_operator_zero Q h hs hk]
      exact actual_uv_residue_basis s p (ε:ℂ) (y t)
    rw [E]
    change uvDiag (z t)+(ε:ℂ) • Λ (z t)+R (t • (B t (y t)))=_
    rw [map_smul]
    exact add_assoc _ _ _
  have E(t:ℝ)(ht:t∈Ioo 0 η):‖Z t‖≤(1/30:ℝ)*‖z t‖:=by
    have EK:ε*‖Λ‖≤1/120:=by
      unfold ε
      apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num:0≤(1:ℝ))) (by positivity)).trans
      field_simp [show ‖Λ‖+1≠0 by positivity] <;>norm_num
    have TK:t*L≤1/120:=by
      have H:t<1/(120*(L+1)):=ht.2.trans_le ((min_le_right ..).trans (min_le_right ..))
      have V: t*(120*(L+1))<1:=(lt_div_iff₀ (by positivity:0<120*(L+1))).mp H
      nlinarith [mul_nonneg ht.1.le L0]
    have N:‖(ε:ℂ) • Λ (z t)‖≤(1/120:ℝ)*‖z t‖:=by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ep]
      calc
        _ ≤ ε*(‖Λ‖*‖z t‖):=mul_le_mul_of_nonneg_left (Λ.le_opNorm _) ep.le
        _ = ε*‖Λ‖*‖z t‖:=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_right EK (norm_nonneg _)
    have P:‖(t:ℝ) • S (B t (y t))‖≤(1/120:ℝ)*‖z t‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
      calc
        _ ≤ t*(‖S‖*‖B t (y t)‖):=mul_le_mul_of_nonneg_left (S.le_opNorm _) ht.1.le
        _ ≤ t*(‖S‖*(‖B t‖*‖y t‖)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((B t).le_opNorm _) (norm_nonneg S)) ht.1.le
        _ ≤ t*(‖S‖*(K*(‖I‖*‖z t‖))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul (AB t ht.1 (Hρ t ht)).2 (YB t) (norm_nonneg _) Kp.le) (norm_nonneg S)) ht.1.le
        _ = t*L*‖z t‖:=by unfold L;ring
        _ ≤ _:=mul_le_mul_of_nonneg_right TK (norm_nonneg _)
    exact (norm_add_le _ _).trans ((add_le_add N P).trans (by nlinarith [norm_nonneg (z t)]))
  obtain ⟨C,Cp,CB⟩:=uv_growth_from_energy ηp (actual_uv_growth_energy ηp Z D E)
  refine ⟨(‖I‖+1)*C,η/2,by positivity,by positivity,?_,?_⟩
  · have H:η≤δ0:=min_le_left ..
    linarith
  · intro t tp ht
    exact (YB t).trans (by
      have F:=mul_le_mul_of_nonneg_left (CB t tp ht) (norm_nonneg I)
      calc
        _ ≤ ‖I‖*(C/sqrt t):=F
        _ ≤ _:=by rw [←mul_div_assoc];exact div_le_div_of_nonneg_right (by nlinarith [Cp]) (sqrt_nonneg t))
#print axioms actual_uv_remainder
#print axioms actual_uv_power_bound
end AdS5CFT4.Gauge.STULongDual
