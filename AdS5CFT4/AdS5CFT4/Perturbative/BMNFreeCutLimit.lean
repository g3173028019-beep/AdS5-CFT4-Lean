import AdS5CFT4.Perturbative.BMNFreeCutPhase
import AdS5CFT4.Perturbative.BMNRawSplitLimit

/-! Exact discrete-to-continuum overlap for the two
orientations of a vacuum block inserted in the two
impurity gaps. The true finite cut uses K=J₁+1 endpoint positions,
but the physical BMN phase denominator is J₁. The
diagonal endpoint multiplicity and its exact normalization
are preserved before the large-charge limit.
Reuse only the independently measured finite-geometric
kernel, not the one-loop dynamical splitting. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Real Complex Filter Finset MeasureTheory
open AdS5CFT4.Perturbative.PPThreeSew
open AdS5CFT4.Perturbative.BMN (expRel mean_limit)
open AdS5CFT4.Perturbative.BMN.GeometricLimit
open scoped Topology Interval

def step(t:ℝ):ℂ:=(2*π*t:ℝ)*Complex.I

theorem phaseSum_geometric(K:ℕ)(t:ℝ):
    phaseSum K t=∑r∈range K,Complex.exp ((r:ℂ)*step t):=by
  unfold phaseSum
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  unfold localPhase phase step
  push_cast
  congr 1;ring

theorem actual_mean {K:ℕ}(P:K≠0)(t:ℝ):
    phaseSum K t/(K:ℂ)=((K+1:ℕ):ℂ)/(K:ℂ)*expMean K (step t):=by
  rw [phaseSum_geometric]
  unfold expMean
  field_simp [Nat.cast_ne_zero.mpr P,Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)]
  <;>ring_nf
  apply sum_congr rfl
  intro i _
  rw [mul_comm (i:ℂ) (step t)]

theorem expRel_actual(t:ℝ):
    expRel (step t)=∫u in (0:ℝ)..1,phase (t*u):=by
  by_cases E:t=0
  · subst t;simp [expRel,step,phase]
  · have D:step t≠0:=by unfold step;push_cast;exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)) (Complex.ofReal_ne_zero.mpr E)) Complex.I_ne_zero
    have W(u:ℝ):phase (t*u)=Complex.exp (step t*(u:ℂ)):=by
      unfold phase step;push_cast;congr 1;ring
    simp_rw [W]
    rw [integral_exp_mul_complex D,expRel,if_neg D]
    simp

theorem expRel_sinc(t:ℝ):expRel (step t)=phase (t/2)*((sinc (π*t):ℝ):ℂ):=by
  rw [expRel_actual,phase_local_period]

theorem expRel_norm_sq(t:ℝ):‖expRel (step t)‖^2=(sinc (π*t))^2:=by
  rw [expRel_sinc,norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem tendsto_cut_mean {K:ℕ→ℕ}{t:ℕ→ℝ}{r:ℝ}
    (G:Tendsto K atTop atTop)(T:Tendsto t atTop (𝓝 0))
    (R:Tendsto (fun j=>((K j+1:ℕ):ℝ)*t j) atTop (𝓝 r)):
    Tendsto (fun j=>phaseSum (K j) (t j)/(K j:ℂ)) atTop (𝓝 (expRel (step r))):=by
  have I:Tendsto (fun j=>((K j+1:ℕ):ℂ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_nhds_zero_nat.comp ((tendsto_add_atTop_nat 1).comp G)
  have I0:Tendsto (fun j=>(K j:ℂ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_nhds_zero_nat.comp G
  have S:Continuous step:=by unfold step;fun_prop
  have U:Tendsto (fun j=>step (t j)) atTop (𝓝 0):=by simpa [step,Function.comp_def] using (S.tendsto 0).comp T
  have V:Tendsto (fun j=>((K j+1:ℕ):ℂ)*step (t j)) atTop (𝓝 (step r)):=by
    have W:=(S.tendsto r).comp R
    apply W.congr'
    exact Eventually.of_forall fun j=>by
      change step (((K j+1:ℕ):ℝ)*t j)=((K j+1:ℕ):ℂ)*step (t j)
      unfold step;push_cast;ring
  have A:=mean_limit I U V
  have B:Tendsto (fun j=>((K j+1:ℕ):ℂ)/(K j:ℂ)) atTop (𝓝 1):=by
    have E:=I0.const_add (1:ℂ)
    rw [add_zero] at E
    apply E.congr'
    filter_upwards [G.eventually_ge_atTop 1] with j H
    change 1+(K j:ℂ)⁻¹=_
    push_cast
    field_simp [show (K j:ℂ)≠0 by exact_mod_cast (show K j≠0 by omega)] <;>ring
  have E:=B.mul A
  rw [one_mul] at E
  apply E.congr'
  filter_upwards [G.eventually_ge_atTop 1] with j H
  exact (actual_mean (show K j≠0 by omega) (t j)).symm

theorem physical_phase_limit (n m:ℤ){P K:ℕ→ℕ}{y:ℝ}
    (HP:Tendsto P atTop atTop)(HK:Tendsto K atTop atTop)
    (Y:Tendsto (fun j=>(K j:ℝ)/(P j:ℝ)) atTop (𝓝 y)):
    let t:=fun j=>(m:ℝ)/(K j:ℝ)-(n:ℝ)/(P j:ℝ)
    Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun j=>(((K j+1)+1:ℕ):ℝ)*t j) atTop (𝓝 ((m:ℝ)-(n:ℝ)*y)):=by
  let t:=fun j=>(m:ℝ)/(K j:ℝ)-(n:ℝ)/(P j:ℝ)
  have A:Tendsto (fun j=>(K j:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_nhds_zero_nat.comp HK
  have B:Tendsto (fun j=>(P j:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_nhds_zero_nat.comp HP
  have C:Tendsto t atTop (𝓝 0):=by
    simpa [t,div_eq_mul_inv] using (A.const_mul (m:ℝ)).sub (B.const_mul (n:ℝ))
  have D:Tendsto (fun j=>(K j:ℝ)*t j) atTop (𝓝 ((m:ℝ)-(n:ℝ)*y)):=by
    have E:=(Y.const_mul (n:ℝ)).const_sub (m:ℝ)
    apply E.congr'
    filter_upwards [HK.eventually_ge_atTop 1] with j H
    change (m:ℝ)-(n:ℝ)*((K j:ℝ)/(P j:ℝ))=(K j:ℝ)*t j
    unfold t
    have N:(K j:ℝ)≠0:=by exact_mod_cast (show K j≠0 by omega)
    rw [mul_sub,show (K j:ℝ)*((m:ℝ)/(K j:ℝ))=(m:ℝ) by field_simp [N] ]
    ring
  refine ⟨C,?_⟩
  have E:=D.add (C.const_mul 2)
  rw [mul_zero,add_zero] at E
  apply E.congr'
  exact Eventually.of_forall fun j=>by push_cast;ring

def freeCutRatio(P K:ℕ)(t:ℝ):ℝ:=
  (cutPair (K+1) t).re/((P:ℝ)*(K:ℝ))

theorem actual_free_cut_overlap (n m:ℤ){P K:ℕ→ℕ}{y:ℝ}
    (HP:Tendsto P atTop atTop)(HK:Tendsto K atTop atTop)
    (Y:Tendsto (fun j=>(K j:ℝ)/(P j:ℝ)) atTop (𝓝 y))(H:0 < y):
    Tendsto (fun j=>freeCutRatio (P j) (K j) ((m:ℝ)/(K j:ℝ)-(n:ℝ)/(P j:ℝ)))
      atTop (𝓝 (‖overlap 0 y n m‖^2)):=by
  let t:=fun j=>(m:ℝ)/(K j:ℝ)-(n:ℝ)/(P j:ℝ)
  let K1:=fun j=>K j+1
  have Kinf:Tendsto K1 atTop atTop:=(tendsto_add_atTop_nat 1).comp HK
  obtain ⟨A,B⟩:=physical_phase_limit n m HP HK Y
  have E:=tendsto_cut_mean Kinf A B
  have F:=E.norm.pow 2
  rw [expRel_norm_sq] at F
  have Z:Tendsto (fun j=>1/(K1 j:ℝ)) atTop (𝓝 0):=by
    simpa [one_div,Function.comp_def] using (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).comp Kinf
  have Q:Tendsto (fun j=>1+(K j:ℝ)⁻¹) atTop (𝓝 1):=by
    simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).comp HK).const_add 1
  have D:=Y.mul (Q.pow 2)
  rw [one_pow,mul_one] at D
  have C:=D.mul (F.add Z)
  rw [add_zero,←actual_overlap_norm_sq (a:=0) H n m] at C
  apply C.congr'
  filter_upwards [HK.eventually_ge_atTop 1,HP.eventually_ge_atTop 1] with j J L
  change (K j:ℝ)/(P j:ℝ)*(1+(K j:ℝ)⁻¹)^2*
      (‖phaseSum (K1 j) (t j)/(K1 j:ℂ)‖^2+1/(K1 j:ℝ))=_
  rw [←normalized_cut_pair (show K1 j≠0 by unfold K1;omega)]
  change (K j:ℝ)/(P j:ℝ)*(1+(K j:ℝ)⁻¹)^2*((cutPair (K j+1) (t j)).re/((K1 j:ℝ)^2))=_
  change (K j:ℝ)/(P j:ℝ)*(1+(K j:ℝ)⁻¹)^2*((cutPair (K j+1) (t j)).re/((K1 j:ℝ)^2))=
    (cutPair (K j+1) (t j)).re/((P j:ℝ)*(K j:ℝ))
  set v:ℝ:=(cutPair (K j+1) (t j)).re
  unfold K1
  push_cast
  field_simp [show (K j:ℝ)≠0 by exact_mod_cast (show K j≠0 by omega),
    show (P j:ℝ)≠0 by exact_mod_cast (show P j≠0 by omega),
    show (K j:ℝ)+1≠0 by positivity] <;>ring

#print axioms expRel_actual
#print axioms actual_free_cut_overlap
end AdS5CFT4.Perturbative.BMNFreeSplit
