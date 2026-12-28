import AdS5CFT4.SUSY.FiniteSchurHorizontalState
import Mathlib.Analysis.Complex.RealDeriv
/-! Actual renormalized OPE tensor in three fixed physical
packet frames. The bra is conjugate linear. V(t) are the
locally constructed normalized states; the source derivative
of the tensor itself is independent physical input. -/
noncomputable section
open BigOperators Matrix Filter
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I J K:Type*}[Fintype I][Fintype J][Fintype K]
  [DecidableEq I][DecidableEq J][DecidableEq K]
abbrev OPETensor(I J K:Type*):=Option I→Option J→Option K→ℂ

def triRead(T:OPETensor I J K)(u:Option I→ℂ)(v:Option J→ℂ)(w:Option K→ℂ):ℂ:=
  ∑i,∑j,∑k,star (u i)*T i j k*v j*w k

lemma tri_bra_add(T:OPETensor I J K)(u p:Option I→ℂ)(v:Option J→ℂ)(w:Option K→ℂ):
    triRead T (u+p) v w=triRead T u v w+triRead T p v w:=by
  simp [triRead,star_add,add_mul,Finset.sum_add_distrib]
lemma tri_mid_add(T:OPETensor I J K)(u:Option I→ℂ)(v p:Option J→ℂ)(w:Option K→ℂ):
    triRead T u (v+p) w=triRead T u v w+triRead T u p w:=by
  simp [triRead,mul_add,add_mul,Finset.sum_add_distrib]
lemma tri_right_add(T:OPETensor I J K)(u:Option I→ℂ)(v:Option J→ℂ)(w p:Option K→ℂ):
    triRead T u v (w+p)=triRead T u v w+triRead T u v p:=by
  simp [triRead,mul_add,Finset.sum_add_distrib]

lemma tri_bra_smul(T:OPETensor I J K)(q:ℂ)(u:Option I→ℂ)(v:Option J→ℂ)(w:Option K→ℂ):
    triRead T (q • u) v w=star q*triRead T u v w:=by
  simp only [triRead,Pi.smul_apply,smul_eq_mul,star_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _
  ring
lemma tri_mid_smul(T:OPETensor I J K)(q:ℂ)(u:Option I→ℂ)(v:Option J→ℂ)(w:Option K→ℂ):
    triRead T u (q • v) w=q*triRead T u v w:=by
  simp only [triRead,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _
  ring
lemma tri_right_smul(T:OPETensor I J K)(q:ℂ)(u:Option I→ℂ)(v:Option J→ℂ)(w:Option K→ℂ):
    triRead T u v (q • w)=q*triRead T u v w:=by
  simp only [triRead,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _
  ring

def localOPE(T:ℝ→OPETensor I J K)(u:ℝ→Option I→ℂ)(v:ℝ→Option J→ℂ)(w:ℝ→Option K→ℂ)(t:ℝ):ℂ:=
  triRead (T t) (u t) (v t) (w t)

def localOPEjet(T:ℝ→OPETensor I J K)(dT:OPETensor I J K)
    (u:ℝ→Option I→ℂ)(v:ℝ→Option J→ℂ)(w:ℝ→Option K→ℂ)(t:ℝ):ℂ:=
  triRead dT (u t) (v t) (w t)+
  triRead (T t) (tangentVec u t) (v t) (w t)+
  triRead (T t) (u t) (tangentVec v t) (w t)+
  triRead (T t) (u t) (v t) (tangentVec w t)

theorem actual_local_OPE_jet(T:ℝ→OPETensor I J K)(dT:OPETensor I J K)
    (u:ℝ→Option I→ℂ)(v:ℝ→Option J→ℂ)(w:ℝ→Option K→ℂ)(t:ℝ)
    (D:∀i j k,HasDerivAt (fun s=>T s i j k) (dT i j k) t)
    (U:∀i,DifferentiableAt ℝ (fun s=>u s i) t)
    (V:∀j,DifferentiableAt ℝ (fun s=>v s j) t)
    (W:∀k,DifferentiableAt ℝ (fun s=>w s k) t):
    HasDerivAt (localOPE T u v w) (localOPEjet T dT u v w t) t:=by
  have dU(i:Option I):HasDerivAt (fun s=>star (u s i)) (star (tangentVec u t i)) t:=
    (Complex.conjCLE:ℂ→L[ℝ]ℂ).hasFDerivAt.comp_hasDerivAt t (U i).hasDerivAt
  have L(i:Option I)(j:Option J)(k:Option K):HasDerivAt
      (fun s=>star (u s i)*T s i j k*v s j*w s k)
      (star (u t i)*dT i j k*v t j*w t k+
       star (tangentVec u t i)*T t i j k*v t j*w t k+
       star (u t i)*T t i j k*tangentVec v t j*w t k+
       star (u t i)*T t i j k*v t j*tangentVec w t k) t:=by
    convert (((dU i).mul (D i j k)).mul (V j).hasDerivAt).mul (W k).hasDerivAt using 1
    simp only [Pi.mul_apply,tangentVec]
    ring
  have R:=HasDerivAt.sum (u:=Finset.univ) (fun i _=>HasDerivAt.sum (u:=Finset.univ)
    (fun j _=>HasDerivAt.sum (u:=Finset.univ) (fun k _=>L i j k)))
  unfold localOPE localOPEjet triRead
  convert R using 1
  · funext s;simp only [Finset.sum_apply]
  · simp only [Finset.sum_add_distrib]

#print axioms actual_local_OPE_jet
end AdS5CFT4.SUSY.FiniteSchur
