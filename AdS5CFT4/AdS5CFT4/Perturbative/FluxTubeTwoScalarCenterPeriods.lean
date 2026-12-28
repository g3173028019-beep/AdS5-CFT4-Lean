import AdS5CFT4.Perturbative.FluxTubeTwoScalarLaplace
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Actual positive-ray moments needed for the two-scalar central
kinematical point. The alternating series is integrated with
summable absolute norms, not a formal expansion at the boundary. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube
open Real MeasureTheory Set Filter
open scoped Topology

def expMoment(a t:ℝ):ℝ:=t*exp (-a*t)

theorem expMoment_integral(a:ℝ)(ha:0<a):
    (∫t in Ioi (0:ℝ),expMoment a t)=1/a^2:=by
  have V:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=a) (by norm_num) ha
  norm_num [Real.Gamma_nat_eq_factorial] at V
  unfold expMoment
  simpa only [one_div,neg_mul] using V

theorem expMoment_L1(a:ℝ)(ha:0<a):IntegrableOn (expMoment a) (Ioi 0):=by
  apply Integrable.of_integral_ne_zero
  rw [expMoment_integral a ha]
  positivity

def bTerm(n:ℕ):ℝ:=1/((n:ℝ)+1)^2
def altTerm(n:ℕ):ℝ:=(-1:ℝ)^n*bTerm n

theorem bTerm_sum:HasSum bTerm (π^2/6):=by
  change HasSum (fun n:ℕ=>1/((n:ℝ)+1)^2) (π^2/6)
  simpa [bTerm,one_div] using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two

theorem altTerm_abs_summable:Summable (fun n=>‖altTerm n‖):=by
  simp only [altTerm,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  apply bTerm_sum.summable.congr
  intro n
  rw [Real.norm_of_nonneg (by unfold bTerm;positivity)]

theorem altTerm_sum:(∑' n,altTerm n)=π^2/12:=by
  have S:=bTerm_sum.summable
  have A:=S.comp_injective (i:=fun n:ℕ=>2*n) (fun i j h=>by dsimp at h;omega)
  have B:=S.comp_injective (i:=fun n:ℕ=>2*n+1) (fun i j h=>by dsimp at h;omega)
  have O:(∑'n:ℕ,bTerm (2*n+1))=(1/4)*(π^2/6):=by
    have E(n:ℕ):bTerm (2*n+1)=(1/4)*bTerm n:=by
      unfold bTerm;push_cast
      rw [show 2*(n:ℝ)+1+1=2*((n:ℝ)+1) by ring,mul_pow]
      field_simp [show (n:ℝ)+1≠0 by positivity]
      <;> ring
    simp_rw [E,tsum_mul_left,bTerm_sum.tsum_eq]
  have Z:=tsum_even_add_odd A B
  rw [bTerm_sum.tsum_eq,O] at Z
  have T:=altTerm_abs_summable.of_norm
  have E:=T.comp_injective (i:=fun n:ℕ=>2*n) (fun i j h=>by dsimp at h;omega)
  have F:=T.comp_injective (i:=fun n:ℕ=>2*n+1) (fun i j h=>by dsimp at h;omega)
  have P(n:ℕ):altTerm (2*n)=bTerm (2*n):=by unfold altTerm;rw [pow_mul];norm_num
  have Q(n:ℕ):altTerm (2*n+1)= -bTerm (2*n+1):=by unfold altTerm;rw [pow_succ,pow_mul];norm_num
  rw [←tsum_even_add_odd E F]
  simp_rw [P,Q,tsum_neg,O]
  linarith

def altPacket(n:ℕ)(t:ℝ):ℝ:=(-1:ℝ)^n*expMoment ((n:ℝ)+1) t

theorem altPacket_L1(n:ℕ):IntegrableOn (altPacket n) (Ioi 0):=
  (expMoment_L1 _ (by positivity)).const_mul _

theorem altPacket_integral(n:ℕ):(∫t in Ioi (0:ℝ),altPacket n t)=altTerm n:=by
  unfold altPacket altTerm bTerm
  rw [integral_const_mul,expMoment_integral _ (by positivity)]

theorem altPacket_norm(n:ℕ):(∫t in Ioi (0:ℝ),‖altPacket n t‖)=bTerm n:=by
  rw [bTerm,←expMoment_integral _ (by positivity)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  unfold altPacket expMoment
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  rw [Real.norm_of_nonneg ht.le,Real.norm_of_nonneg (exp_pos _).le]

def centerB(t:ℝ):ℝ:=t*exp (-t)/(1+exp (-t))

theorem centerB_geometric(t:ℝ)(ht:0<t):
    HasSum (fun n=>altPacket n t) (centerB t):=by
  have H:|-(exp (-t))|<1:=by rw [abs_neg,abs_of_pos (exp_pos _),exp_lt_one_iff];linarith
  have S:=(hasSum_geometric_of_abs_lt_one H).mul_left (t*exp (-t))
  have E(n:ℕ):t*exp (-t)*(-(exp (-t)))^n=altPacket n t:=by
    unfold altPacket expMoment
    rw [neg_pow,←exp_natCast_mul]
    calc
      _=(-1:ℝ)^n*t*(exp (-t)*exp ((n:ℝ)* -t)):=by ring
      _=_:=by
        rw [←exp_add,show -t+(n:ℝ)* -t= -((n:ℝ)+1)*t by ring]
        ring
  convert S.congr_fun (fun n=>(E n).symm) using 1
  unfold centerB
  ring

theorem centerB_integral:(∫t in Ioi (0:ℝ),centerB t)=π^2/12:=by
  calc
    _=∫t in Ioi (0:ℝ),∑' n,altPacket n t:=
      setIntegral_congr_fun measurableSet_Ioi fun t ht=>(centerB_geometric t ht).tsum_eq.symm
    _=∑' n,∫t in Ioi (0:ℝ),altPacket n t:=by
      exact (integral_tsum_of_summable_integral_norm altPacket_L1
        (by simpa only [altPacket_norm] using bTerm_sum.summable)).symm
    _=_:=by simp_rw [altPacket_integral];exact altTerm_sum

def centerC(t:ℝ):ℝ:=t*exp (-t)/(1+exp (-t))^2

theorem centerC_L1:IntegrableOn centerC (Ioi 0):=by
  apply (expMoment_L1 1 (by norm_num)).norm.mono'
    (show AEStronglyMeasurable centerC (volume.restrict (Ioi 0)) from
      (show Measurable centerC by unfold centerC;fun_prop).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have A:0≤t*exp (-t):=mul_nonneg ht.le (exp_pos _).le
  unfold centerC expMoment
  simp only [one_mul,neg_one_mul,Real.norm_eq_abs,abs_of_nonneg A]
  rw [abs_of_nonneg (by positivity)]
  exact div_le_self A (by nlinarith [exp_pos (-t)])

def centerCPrimitive(t:ℝ):ℝ:=-t*exp (-t)/(1+exp (-t))-log (1+exp (-t))

theorem centerC_jet(t:ℝ):HasDerivAt centerCPrimitive (centerC t) t:=by
  have A:HasDerivAt (fun u=>exp (-u)) (-exp (-t)) t:=by
    simpa using (hasDerivAt_id t).neg.exp
  have B:=A.const_add 1
  have C:=((hasDerivAt_id t).neg.mul A).div B (by positivity)
  have D:=B.log (by positivity)
  convert C.sub D using 1
  · rfl
  · unfold centerC
    simp only [Pi.mul_apply,Pi.neg_apply,id_eq]
    field_simp [show 1+exp (-t)≠0 by positivity]
    ring

theorem centerC_primitive_lim:Tendsto centerCPrimitive atTop (𝓝 0):=by
  have X:=tendsto_exp_neg_atTop_nhds_zero
  have T:Tendsto (fun t:ℝ=>t*exp (-t)) atTop (𝓝 0):=by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have D:=X.const_add 1
  have R:=T.neg.div D (by norm_num)
  have L:=D.log (by norm_num)
  have H:=R.sub L
  have E:centerCPrimitive=(fun t:ℝ=> -(t*exp (-t))/(1+exp (-t))-log (1+exp (-t))):=by
    funext t;unfold centerCPrimitive;ring
  rw [E]
  simpa using H

theorem centerC_integral:(∫t in Ioi (0:ℝ),centerC t)=log 2:=by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _=>centerC_jet t) centerC_L1 centerC_primitive_lim]
  norm_num [centerCPrimitive]

#print axioms centerB_integral
#print axioms centerC_integral
end AdS5CFT4.Perturbative.FluxTube
