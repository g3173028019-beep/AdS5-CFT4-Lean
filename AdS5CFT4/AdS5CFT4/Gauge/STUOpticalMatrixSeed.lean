import AdS5CFT4.Gauge.STURCurrentModeBoundary
import AdS5CFT4.Gauge.STURCurrentModePhysical
/-! Exact static transfer of the three unequal physical R currents
as a compact 3×3 matrix, with analytic inverse on the whole closed
nonextremal exterior. The earlier actual static areal solution
is reused, not replaced by the identity. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUOptical
open Real Set Finset Matrix AdS5CFT4.Moduli.STU
open scoped BigOperators
abbrev I:=Fin 3
abbrev Mat:=Matrix I I ℝ
abbrev Vec:=I→ℝ
structure Params where
  Q : Charge
  h : ℝ
  hp : 0<h
  qp : ∀i,0≤Q i
  temp : 0<2+STUTensor.s1 Q h-STUTensor.s3 Q h
def Hb(P:Params)(u:ℝ)(i:I):ℝ:=P.h^2+P.Q i*u^2
def b(P:Params)(i:I):ℝ:=sqrt (P.Q i)
def v(P:Params)(u:ℝ)(i:I):ℝ:=b P i*u^2/(2*Hb P u i)
def den(P:Params)(u:ℝ):ℝ:=1-∑i:I,b P i*v P u i
def S(P:Params)(u:ℝ):Mat:=fun i j=>(1:Mat) i j-v P u i*b P j
def Sinv(P:Params)(u:ℝ):Mat:=fun i j=>(1:Mat) i j+v P u i*b P j/den P u
theorem Hbpos(P:Params)(u:ℝ)(i:I):0<Hb P u i:=by
  unfold Hb
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos P.hp) (mul_nonneg (P.qp i) (sq_nonneg _))
theorem Hrelation(P:Params)(u:ℝ)(i:I):Hb P u i=P.h^2*STURCurrentMode.H P.Q P.h u i:=by
  unfold Hb STURCurrentMode.H STUTensor.a
  field_simp [P.hp.ne'] <;>ring
theorem b_sq(P:Params)(i:I):(b P i)^2=P.Q i:=Real.sq_sqrt (P.qp i)
theorem overlap_identity(P:Params)(u:ℝ)(i:I):
    b P i*v P u i=P.Q i*u^2/(2*Hb P u i):=by
  unfold v
  rw [show b P i*(b P i*u^2/(2*Hb P u i))=(b P i)^2*u^2/(2*Hb P u i) by ring,b_sq]
theorem den_horizon(P:Params):0<den P 1:=by
  -- The actual sT/(ε+p) factor is positive on this branch.
  have H0:0<P.h^2+P.Q 0:=by simpa [Hb] using Hbpos P 1 0
  have H1:0<P.h^2+P.Q 1:=by simpa [Hb] using Hbpos P 1 1
  have H2:0<P.h^2+P.Q 2:=by simpa [Hb] using Hbpos P 1 2
  let κ:=fun i:I=>P.Q i/P.h^2
  have E:0<2+κ 0+κ 1+κ 2-κ 0*κ 1*κ 2:=by
    unfold κ
    simpa [STUTensor.s1,STUTensor.s3,STUTensor.a,add_assoc] using P.temp
  have A(i:I):1+κ i>0:=by unfold κ; positivity [P.qp i]
  have D:den P 1=(2+κ 0+κ 1+κ 2-κ 0*κ 1*κ 2)/(2*(1+κ 0)*(1+κ 1)*(1+κ 2)):=by
    unfold den
    simp_rw [overlap_identity]
    simp only [Fin.sum_univ_three,one_pow,mul_one]
    unfold κ Hb
    field_simp [P.hp.ne',H0.ne',H1.ne',H2.ne'] <;>ring
  rw [D]
  exact div_pos E (by positivity [A 0,A 1,A 2])
theorem fraction_mono(P:Params){u:ℝ}(hu:u∈Set.Icc 0 1)(i:I):b P i*v P u i≤b P i*v P 1 i:=by
  rw [overlap_identity,overlap_identity,one_pow,mul_one]
  apply (div_le_div_iff₀ (mul_pos (by norm_num) (Hbpos P u i)) (mul_pos (by norm_num) (Hbpos P 1 i))).mpr
  have U:u^2≤1:=pow_le_one₀ hu.1 hu.2
  have X:=mul_nonneg (mul_nonneg (P.qp i) (sq_nonneg P.h)) (sub_nonneg.mpr U)
  unfold Hb
  nlinarith only [X]
theorem den_pos(P:Params){u:ℝ}(hu:u∈Set.Icc 0 1):0<den P u:=by
  have E:=den_horizon P
  have F:den P 1≤den P u:=by
    unfold den
    exact sub_le_sub_left (Finset.sum_le_sum (fun i _=>fraction_mono P hu i)) _
  exact E.trans_le F
theorem both_inverse(P:Params){u:ℝ}(hu:u∈Set.Icc 0 1):
    S P u*Sinv P u=1 ∧ Sinv P u*S P u=1:=by
  have N:den P u≠0:=(den_pos P hu).ne'
  constructor <;>ext i j
  all_goals
    fin_cases i <;>fin_cases j <;>
    norm_num [S,Sinv,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_three] <;>
    field_simp [N] <;>unfold den <;>norm_num [Fin.sum_univ_three] <;>ring <;>simp
theorem S_zero(P:Params):S P 0=1:=by ext i j;simp [S,v]
theorem static_binding(P:Params){u:ℝ}(hu:0<u)(a:Vec)(i:I):
    (S P u *ᵥ a) i=STUIncoherent.modeA P.Q a (P.h/u) i:=by
  have H(i:I):Hb P u i=(u^2)*B P.Q (P.h/u) i:=by
    unfold Hb B
    field_simp [hu.ne'] <;>ring
  unfold S STUIncoherent.modeA STUIncoherent.overlap Matrix.mulVec dotProduct
  simp only [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
  have E:∑j:I,(1:Mat) i j*a j=a i:=by simp [Matrix.one_apply]
  rw [E]
  have F:∑j:I,v P u i*b P j*a j=v P u i*(∑j:I,b P j*a j):=by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
  rw [F]
  unfold v b
  rw [H]
  field_simp [hu.ne',(Bpos (div_pos P.hp hu) P.qp i).ne'] <;>ring
theorem v_jet(P:Params)(u:ℝ)(i:I):HasDerivAt (fun t=>v P t i) (b P i*P.h^2*u/(Hb P u i)^2) u:=by
  have H:HasDerivAt (fun t=>Hb P t i) (2*P.Q i*u) u:=by
    unfold Hb
    convert (((hasDerivAt_pow 2 u).const_mul (P.Q i)).const_add (P.h^2)) using 1 <;>ring
  apply (((hasDerivAt_pow 2 u).const_mul (b P i)).div (H.const_mul 2)
      (mul_ne_zero (by norm_num) (Hbpos P u i).ne')).congr_deriv
  field_simp [(Hbpos P u i).ne']
  unfold Hb
  ring
def SD(P:Params)(u:ℝ):Mat:=fun i j=> -b P i*P.h^2*u*b P j/(Hb P u i)^2
theorem S_jet(P:Params)(u:ℝ)(i j:I):
    HasDerivAt (fun t=>S P t i j) (SD P u i j) u:=by
  apply (((v_jet P u i).mul_const (b P j)).const_sub ((1:Mat) i j)).congr_deriv
  unfold SD;ring
#print axioms both_inverse
#print axioms static_binding
#print axioms S_jet
end AdS5CFT4.Gauge.STUOptical
