import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.D3TransverseNullMomentum
open Real Finset Matrix
open scoped BigOperators
abbrev I:=Fin 4
abbrev Mat:=Matrix I I ℝ
def e0(i:I):ℝ:=if i=0 then 1 else 0
def e1(i:I):ℝ:=if i=1 then 1 else 0
def n(i j:I):ℝ:=e0 i*e0 j
/-- hep-th/9810123v3 Eq3.14: use u=t−x¹, v=(t+x¹)/2, so
−2du dv=−dt²+dx¹², K=Ksrc−1 without factor two. -/
def q(K:ℝ):Mat:=!![K,-1,0,0;-1,0,0,0;0,0,1,0;0,0,0,1]
def qi(K:ℝ):Mat:=!![0,-1,0,0;-1,-K,0,0;0,0,1,0;0,0,0,1]
lemma qlinear(K:ℝ)(i j:I):q K i j=q 0 i j+K*n i j:=by
  fin_cases i <;> fin_cases j <;> norm_num [q,n,e0]
theorem actual_inverse(K:ℝ):qi K*q K=1:=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [q,qi,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]
lemma qJet {K:ℝ→ℝ}{t p:ℝ}(h:HasDerivAt K p t)(i j:I):HasDerivAt (fun s=>q (K s) i j) (p*n i j) t:=by
  have E:(fun s=>q (K s) i j)=(fun s=>q 0 i j+K s*n i j):=funext fun s=>qlinear (K s) i j
  rw [E];exact (h.mul_const (n i j)).const_add (q 0 i j)
def jet(K d p:ℝ)(i j:I):ℝ:= -2*d*q K i j+p*n i j
theorem actual_metricJet {A K:ℝ→ℝ}{t d p:ℝ}(ha:HasDerivAt A d t)(hk:HasDerivAt K p t)(i j:I):
    HasDerivAt (fun s=>exp (-2*A s)*q (K s) i j) (exp (-2*A t)*jet (K t) d p i j) t:=by
  apply (((ha.const_mul (-2)).exp).mul (qJet hk i j)).congr_deriv
  unfold jet;ring
def lower(A K d p:ℝ)(i j:I):ℝ:=-(exp (-4*A)/2)*jet K d p i j
def upper(K d p:ℝ)(i j:I):ℝ:=∑ l:I,qi K i l*jet K d p l j/2
lemma actual_lower(A K d p:ℝ)(i j:I):lower A K d p i j=exp (-4*A)*(d*q K i j-p*n i j/2):=by unfold lower jet;ring
lemma actual_upper(K d p:ℝ)(i j:I):upper K d p i j= -d*(if i=j then 1 else 0)-p*e1 i*e0 j/2:=by
  fin_cases i <;>fin_cases j <;>norm_num [upper,jet,q,qi,n,e0,e1,Fin.sum_univ_succ] <;>ring
def dEx(p:ℝ)(k i j:I):ℝ:=p*e0 k*n i j
def wconn(K p:ℝ)(k i j:I):ℝ:=∑l:I,qi K k l/2*(dEx p i l j+dEx p j l i-dEx p l i j)
lemma actual_wconn(K p:ℝ)(k i j:I):wconn K p k i j= -(p/2)*e1 k*e0 i*e0 j:=by
  have S:(∑l:I,qi K k l*e0 l)= -e1 k:=by fin_cases k <;> norm_num [qi,e0,e1,Fin.sum_univ_succ]
  calc
    _=(p*e0 i*e0 j/2)*(∑l:I,qi K k l*e0 l):=by
      unfold wconn;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro l hl;unfold dEx n;ring
    _=_:=by rw [S];ring
/-- Γ^v_uu sole nonzero external slot, contracted derivative vanishes ∂_v K=0. -/
lemma actual_wconn_zero(K p:ℝ)(i j:I):(∑k:I,wconn K p k k i)=0 ∧ (∑k:I,∑l:I,wconn K p k i l*wconn K p l j k)=0:=by
  have he(k:I):e1 k*e0 k=0:=by fin_cases k <;>norm_num [e0,e1]
  constructor
  · apply Finset.sum_eq_zero;intro k hk;rw [actual_wconn]
    calc
      _=(-(p/2)*e0 i)*(e1 k*e0 k):=by ring
      _=0:=by rw [he];ring
  · apply Finset.sum_eq_zero;intro k hk;apply Finset.sum_eq_zero;intro l hl
    rw [actual_wconn,actual_wconn]
    calc
      _=(p/2)^2*e0 i*e0 j*(e1 k*e0 k)*(e1 l*e0 l):=by ring
      _=0:=by rw [he];ring
def lowerSlope(A K d p dd pp:ℝ)(i j:I):ℝ:=exp (-4*A)*((dd-4*d^2)*q K i j+(3*d*p-pp/2)*n i j)
theorem actual_lowerJet {A K d p:ℝ→ℝ}{t dd pp:ℝ}(ha:HasDerivAt A (d t) t)(hk:HasDerivAt K (p t) t)
    (hd:HasDerivAt d dd t)(hp:HasDerivAt p pp t)(i j:I):
    HasDerivAt (fun s=>lower (A s) (K s) (d s) (p s) i j) (lowerSlope (A t) (K t) (d t) (p t) dd pp i j) t:=by
  simp_rw [actual_lower]
  apply (((ha.const_mul (-4)).exp).mul ((hd.mul (qJet hk i j)).sub ((hp.mul_const (n i j)).div_const 2))).congr_deriv
  unfold lowerSlope;simp only [Pi.sub_apply,Pi.mul_apply];ring
def traceN(K d p:ℝ):ℝ:=(∑i:I,upper K d p i i)+6*d
lemma actual_trace(K d p:ℝ):traceN K d p=2*d:=by
  unfold traceN;simp_rw [actual_upper];norm_num [e0,e1,Fin.sum_univ_succ] <;>ring
def cross(A K d p:ℝ)(i j:I):ℝ:=∑l:I,(upper K d p l i*lower A K d p j l+upper K d p l j*lower A K d p i l)
lemma actual_cross(A K d p:ℝ)(i j:I):cross A K d p i j= -2*d*lower A K d p i j+exp (-4*A)*d*p*n i j:=by
  unfold cross;simp_rw [actual_upper,actual_lower]
  fin_cases i <;>fin_cases j <;>norm_num [q,n,e0,e1,Fin.sum_univ_succ] <;>ring
/-- Per transverse index term original R_ij: lower derivative, full trace
Γ^M_Ma=−4d+6d, and two external/internal cross terms. -/
def ricciTerm(A K d p dd pp:ℝ)(i j:I):ℝ:=lowerSlope A K d p dd pp i j+traceN K d p*lower A K d p i j-cross A K d p i j
lemma actual_ricciTerm(A K d p dd pp:ℝ)(i j:I):ricciTerm A K d p dd pp i j=exp (-4*A)*(dd*q K i j-pp*n i j/2):=by
  rw [ricciTerm,actual_trace,actual_cross,actual_lower];unfold lowerSlope;ring
def RicciExternal(A K:ℝ)(d p dd pp:Fin 6→ℝ)(i j:I):ℝ:=∑z:Fin 6,ricciTerm A K (d z) (p z) (dd z) (pp z) i j
theorem actual_RicciExternal(A K:ℝ)(d p dd pp:Fin 6→ℝ)(i j:I):
    RicciExternal A K d p dd pp i j=exp (-4*A)*((∑z:Fin 6,dd z)*q K i j-(∑z:Fin 6,pp z)*n i j/2):=by
  unfold RicciExternal;simp_rw [actual_ricciTerm]
  simp only [Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_div,mul_sub]
/-- F5 covariant stress external pullback same coefficient; other background
rows not asserted here. Actual background harmonic H gives Σdd=−4Σd² as earlier. -/
theorem actual_null_Einstein_row(A K s:ℝ)(d p dd pp:Fin 6→ℝ)(h:(∑z:Fin 6,dd z)=s):
    (∀i j:I,RicciExternal A K d p dd pp i j=exp (-4*A)*s*q K i j) ↔ (∑z:Fin 6,pp z)=0:=by
  constructor
  · intro eq;have E:=eq 0 0
    rw [actual_RicciExternal,h] at E
    norm_num [q,n,e0] at E
    have he:exp (-4*A)≠0:=Real.exp_ne_zero _
    have M:exp (-4*A)*((∑z:Fin 6,pp z)/2)=0:=by rw [show -4*A=-(4*A) by ring];linear_combination -E
    rcases mul_eq_zero.mp M with f|f
    · exact False.elim (he f)
    · linarith
  · intro hp i j;rw [actual_RicciExternal,h,hp];ring
def tilt(K:ℝ):Mat:=!![1,0,0,0;-K/2,1,0,0;0,0,1,0;0,0,0,1]
theorem actual_tilt(K:ℝ):(tilt K)ᵀ*q 0*tilt K=q K:=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [tilt,q,Matrix.mul_apply,Fin.sum_univ_succ] <;>ring
lemma actual_tilt_det(K:ℝ):(tilt K).det=1:=by
  rw [Matrix.det_of_isLowerTriangular (tilt K)]
  · simp [tilt,Fin.prod_univ_succ]
  · intro i j hij;change i<j at hij
    fin_cases i <;>fin_cases j <;>simp_all [tilt]
theorem actual_F5_stress_tilt(K s:ℝ):(tilt K)ᵀ*(s•q 0)*tilt K=s•q K:=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [tilt,q,Matrix.mul_apply,Fin.sum_univ_succ] <;>ring
/-- FG K=Q/r⁴ isolated throat z=L²/r; physical N²/(2π²) stress coefficient and Page input. -/
theorem actual_throat_FG(r L Q:ℝ)(hr:0<r)(hL:0<L):Q/r^4=Q*(L^2/r)^4/L^8:=by
  field_simp [hr.ne',hL.ne'] <;>ring
theorem actual_momentum_dictionary(N L gs a Q:ℝ)(hN:0<N)(hL:0<L)(hg:0<gs)(ha:0<a)(flux:L^4=4*Real.pi*gs*N*a^2):
    (N^2/(2*Real.pi^2))*(Q/L^8)=Q/(32*Real.pi^4*gs^2*a^4):=by
  rw [show L^8=(L^4)^2 by ring,flux]
  field_simp [hN.ne',hg.ne',ha.ne',Real.pi_ne_zero] <;>ring
#print axioms actual_metricJet
#print axioms actual_lowerJet
#print axioms actual_RicciExternal
#print axioms actual_null_Einstein_row
#print axioms actual_F5_stress_tilt
#print axioms actual_momentum_dictionary
end AdS5CFT4.Moduli.D3TransverseNullMomentum
