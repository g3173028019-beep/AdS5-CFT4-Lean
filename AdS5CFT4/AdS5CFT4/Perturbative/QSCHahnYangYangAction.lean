import AdS5CFT4.Perturbative.QSCHahnNoncompactCounting
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! # Actual noncompact Yang--Yang action and directional derivative
The primitive has actual derivative atan(c x). Repulsive pair
interaction enters with a plus sign from the literal noncompact
scattering phase. The symmetric double sum is halved, and its
directional derivative is precisely the measured SL(2) counting
equations minus the chosen quantum target. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Real Finset
open scoped BigOperators

def atanPrimitive(c x:ℝ):ℝ:=x*arctan (c*x)-log (1+(c*x)^2)/(2*c)

theorem atan_scaled_jet(c x:ℝ):HasDerivAt (fun y:ℝ=>arctan (c*y)) (c/(1+(c*x)^2)) x:=by
  convert (Real.hasDerivAt_arctan (c*x)).comp x ((hasDerivAt_id' x).const_mul c) using 1
  · rfl
  · ring

theorem atanPrimitive_jet {c:ℝ}(C:c≠0)(x:ℝ):
    HasDerivAt (atanPrimitive c) (arctan (c*x)) x:=by
  have N:1+(c*x)^2≠0:=by positivity
  have W:HasDerivAt (fun y:ℝ=>1+(c*y)^2) (2*c^2*x) x:=by
    convert (((hasDerivAt_id' x).const_mul c).pow 2).const_add 1 using 1
    ring
  have L:HasDerivAt (fun y:ℝ=>log (1+(c*y)^2)) ((1+(c*x)^2)⁻¹*(2*c^2*x)) x:=by
    exact (Real.hasDerivAt_log N).comp x W
  unfold atanPrimitive
  convert ((hasDerivAt_id' x).mul (atan_scaled_jet c x)).sub (L.div_const (2*c)) using 1
  field_simp [C,N] <;>ring

def yyAction {n:ℕ}(b r:Fin n→ℝ):ℝ:=2*(∑i,atanPrimitive 2 (r i))+
    (1/2)*(∑i,∑j,atanPrimitive 1 (r i-r j))-(∑i,b i*r i)

def rootPath {n:ℕ}(r v:Fin n→ℝ)(t:ℝ)(i:Fin n):ℝ:=r i+t*v i

def yyLineFirst {n:ℕ}(b r v:Fin n→ℝ)(t:ℝ):ℝ:=
    2*(∑i,v i*arctan (2*rootPath r v t i))+
    (1/2)*(∑i,∑j,(v i-v j)*arctan (rootPath r v t i-rootPath r v t j))-
    ∑i,b i*v i

theorem rootPath_jet {n:ℕ}(r v:Fin n→ℝ)(i:Fin n)(t:ℝ):
    HasDerivAt (fun s=>rootPath r v s i) (v i) t:=by
  unfold rootPath
  simpa using ((hasDerivAt_id' t).mul_const (v i)).const_add (r i)

theorem yyLine_jet {n:ℕ}(b r v:Fin n→ℝ)(t:ℝ):
    HasDerivAt (fun s=>yyAction b (rootPath r v s)) (yyLineFirst b r v t) t:=by
  have A(i:Fin n):HasDerivAt (fun s=>atanPrimitive 2 (rootPath r v s i))
      (v i*arctan (2*rootPath r v t i)) t:=by
    convert (atanPrimitive_jet (by norm_num: (2:ℝ)≠0) (rootPath r v t i)).comp t (rootPath_jet r v i t) using 1
    · rfl
    · ring
  have B(i j:Fin n):HasDerivAt (fun s=>atanPrimitive 1 (rootPath r v s i-rootPath r v s j))
      ((v i-v j)*arctan (rootPath r v t i-rootPath r v t j)) t:=by
    convert (atanPrimitive_jet (by norm_num:(1:ℝ)≠0) _).comp t ((rootPath_jet r v i t).sub (rootPath_jet r v j t)) using 1
    · rfl
    · simp only [Pi.sub_apply,one_mul]
      ring
  have C0 (i:Fin n):HasDerivAt (fun s=>b i*rootPath r v s i) (b i*v i) t:=
    (rootPath_jet r v i t).const_mul _
  have D0:=HasDerivAt.fun_sum (u:=univ) (fun i _=>A i)
  have D1:=HasDerivAt.fun_sum (u:=univ) (fun i _=>HasDerivAt.fun_sum (u:=univ) (fun j _=>B i j))
  have D2:=HasDerivAt.fun_sum (u:=univ) (fun i _=>C0 i)
  unfold yyAction yyLineFirst
  convert ((D0.const_mul 2).add (D1.const_mul (1/2))).sub D2 using 1 <;> rfl

theorem antisym_pair {n:ℕ}(w v:Fin n→ℝ):
    (1/2)*(∑i,∑j,(v i-v j)*arctan (w i-w j))=
    ∑i,v i*(∑j,arctan (w i-w j)):=by
  have E:(∑i,∑j,v j*arctan (w i-w j))= -(∑i,∑j,v i*arctan (w i-w j)):=by
    rw [sum_comm,←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [show w j-w i= -(w i-w j) by ring,Real.arctan_neg]
    ring
  simp only [sub_mul,sum_sub_distrib,mul_sum]
  rw [E]
  ring

theorem yyLineFirst_phase {n:ℕ}(b r v:Fin n→ℝ)(t:ℝ):
    yyLineFirst b r v t=∑i,v i*(sl2Phase (rootPath r v t) (rootPath r v t i)-b i):=by
  unfold yyLineFirst
  rw [antisym_pair]
  simp_rw [sl2Phase_arctan]
  simp only [mul_add,mul_sub,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.atanPrimitive_jet
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.yyLine_jet
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.yyLineFirst_phase
