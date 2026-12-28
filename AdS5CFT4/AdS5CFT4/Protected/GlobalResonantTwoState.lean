import AdS5CFT4.Protected.GlobalResonantWittenPole
noncomputable section
namespace AdS5CFT4.Protected.GlobalResonantCubic
open Real Matrix Filter Finset Set
open AdS5CFT4.Protected.GlobalCubicExchange (read2 actual_read2 stateBasis normalAAB normalWord normalAA aA adA aB adB true_cubic_transition)
open scoped Matrix Topology BigOperators
abbrev Mat2:=Matrix (Fin 2) (Fin 2) ℝ
lemma reverse_read:read2 2 0 (normalAAB (stateBasis 0 1))=sqrt 2:=by
 rw [actual_read2,AdS5CFT4.Protected.GlobalCubicExchange.normalAAB,Fintype.sum_prod_type]
 simp_rw [Fintype.sum_prod_type,Fintype.sum_bool]
 norm_num [normalWord,normalAA,aA,adA,aB,adB,stateBasis]
lemma diagonal_read:(read2 2 0 (normalAAB (stateBasis 2 0))=0) ∧ (read2 0 1 (normalAAB (stateBasis 0 1))=0):=by
 constructor <;>rw [actual_read2,AdS5CFT4.Protected.GlobalCubicExchange.normalAAB,Fintype.sum_prod_type] <;>
  simp_rw [Fintype.sum_prod_type,Fintype.sum_bool] <;>norm_num [normalWord,normalAA,aA,adA,aB,adB,stateBasis]
def occ:Fin 2→ℕ×ℕ:=![(2,0),(0,1)]
def measured(L a b g:ℝ):Mat2:=fun i j=>
 (a*(occ i).1+b*(occ i).2)*stateBasis (occ j).1 (occ j).2 (occ i)+
 g/2*overlap L a b*read2 (occ i).1 (occ i).2 (normalAAB (stateBasis (occ j).1 (occ j).2))
def center(a b:ℝ):ℝ:=(2*a+b)/2
def detuning(a b:ℝ):ℝ:=(2*a-b)/2
def H(m d v:ℝ):Mat2:=!![m+d,v;v,m-d]
theorem actual_projected_H(L a b g:ℝ):measured L a b g=H (center a b) (detuning a b) (V L a b g):=by
 ext i j;fin_cases i <;>fin_cases j <;>
  simp [measured,occ,H,center,detuning,V,stateBasis,true_cubic_transition,reverse_read,diagonal_read.1,diagonal_read.2] <;>ring

def radius(d v:ℝ):ℝ:=sqrt (d^2+v^2)
lemma radius_sq(d v:ℝ):radius d v^2=d^2+v^2:=sq_sqrt (by positivity)
lemma radius_pos{d v:ℝ}(hv:v≠0):0<radius d v:=sqrt_pos.mpr (by positivity [sq_pos_of_ne_zero hv])
def sgn(s:Bool):ℝ:=if s then 1 else -1
def E(m d v:ℝ)(s:Bool):ℝ:=m+sgn s*radius d v
def P(d v:ℝ)(s:Bool):Mat2:=!![(1+sgn s*d/radius d v)/2,sgn s*v/(2*radius d v);sgn s*v/(2*radius d v),(1-sgn s*d/radius d v)/2]

theorem full_projectors(m d v:ℝ)(hv:v≠0):
 (∀s,H m d v*P d v s=E m d v s • P d v s) ∧
 (∀s,P d v s*P d v s=P d v s) ∧ P d v true*P d v false=0 ∧ P d v true+P d v false=1:=by
 have R:radius d v≠0:=(radius_pos (d:=d) hv).ne'
 have R2:=radius_sq d v
 refine ⟨?_,?_,?_,?_⟩
 · intro s;cases s <;>ext i j <;>fin_cases i <;>fin_cases j <;>
    simp [H,P,E,sgn,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul] <;>field_simp [R] <;>nlinarith [R2]
 · intro s;cases s <;>ext i j <;>fin_cases i <;>fin_cases j <;>
    simp [P,sgn,Matrix.mul_apply,Fin.sum_univ_two] <;>field_simp [R] <;>nlinarith [R2]
 · ext i j;fin_cases i <;>fin_cases j <;>simp [P,sgn,Matrix.mul_apply,Fin.sum_univ_two] <;>field_simp [R] <;>nlinarith [R2]
 · ext i j;fin_cases i <;>fin_cases j <;>simp [P,sgn,Matrix.one_apply] <;>ring

def leading:Fin 2→ℝ:=![sqrt 2,0]
def wt(d v:ℝ)(s:Bool):ℝ:=dotProduct leading (P d v s *ᵥ leading)
lemma source_weight(d v:ℝ)(s:Bool):wt d v s=1+sgn s*d/radius d v:=by
 have S:sqrt (2:ℝ)^2=2:=sq_sqrt (by norm_num)
 unfold wt leading
 simp [P,dotProduct,Matrix.mulVec,Fin.sum_univ_two]
 calc _=(sqrt 2)^2*((1+sgn s*d/radius d v)/2):=by ring
      _=_:=by rw [S];ring

theorem no_pole_at_crossing(m v:ℝ)(hv:v≠0):E m 0 v true-E m 0 v false=2*|v| ∧ wt 0 v true=1 ∧ wt 0 v false=1:=by
 rw [source_weight,source_weight]
 simp [E,sgn,radius,sqrt_sq_eq_abs] <;>ring

theorem physical_gap_and_weights(m d v:ℝ)(hv:v≠0):
 0<E m d v true-E m d v false ∧ 0<wt d v true ∧ 0<wt d v false ∧ wt d v true+wt d v false=2:=by
 have R:=radius_pos (d:=d) hv
 have R2:=radius_sq d v
 have V2:=sq_pos_of_ne_zero hv
 have hi:d<radius d v:=by
  by_contra! F
  have X:=mul_nonneg (sub_nonneg.mpr F) (show 0≤d+radius d v by linarith)
  nlinarith
 have lo:-radius d v<d:=by
  by_contra! F
  have X:=mul_nonneg (show 0≤-d-radius d v by linarith) (show 0≤-d+radius d v by linarith)
  nlinarith
 rw [source_weight,source_weight]
 simp only [E,sgn,if_true,Bool.false_eq_true,if_false,one_mul,neg_one_mul]
 exact ⟨by linarith,by have X:= (lt_div_iff₀ R).2 (show -1*radius d v<d by linarith);linarith,
  by have X: d/radius d v<1:=(div_lt_iff₀ R).2 (by simpa using hi);rw [neg_div];linarith,by ring⟩
lemma lower_ratio{d v:ℝ}(hd:0<d)(hv:v≠0):wt d v false/v^2=1/(radius d v*(radius d v+d)):=by
 rw [source_weight];simp only [sgn,Bool.false_eq_true,if_false,neg_one_mul]
 have R:=radius_pos (d:=d) hv
 have R2:=radius_sq d v
 field_simp [R.ne',hv,show radius d v+d≠0 by positivity] <;>nlinarith [R2]
theorem weak_mixing_weight{d:ℝ}(hd:0<d):Tendsto (fun v=>wt d v false/v^2) (𝓝[>] 0) (𝓝 (1/(2*d^2))) :=by
 have HR:Continuous (radius d):=by unfold radius;fun_prop
 have R0:radius d 0=d:=by simp [radius,sqrt_sq_eq_abs,abs_of_pos hd]
 have D0:radius d 0*(radius d 0+d)≠0:=by rw [R0];positivity
 have HC:ContinuousAt (fun v:ℝ=>1/(radius d v*(radius d v+d))) 0:=(continuousAt_const.div (HR.continuousAt.mul (HR.continuousAt.add continuousAt_const)) D0)
 have T:=HC.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
 change Tendsto _ _ (𝓝 (1/(radius d 0*(radius d 0+d)))) at T
 rw [R0,show d*(d+d)=2*d^2 by ring] at T
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin] with v hv
 exact (lower_ratio hd hv.ne').symm
#print axioms actual_projected_H
#print axioms full_projectors
#print axioms physical_gap_and_weights
#print axioms weak_mixing_weight
end AdS5CFT4.Protected.GlobalResonantCubic
