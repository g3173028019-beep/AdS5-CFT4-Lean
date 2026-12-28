import AdS5CFT4.Perturbative.QSCHahnYangYangAction
import Mathlib.Analysis.Convex.Deriv
/-! # Literal Yang--Yang action globally strictly convex
The second directional derivative consists of the positive bare
Cauchy kernel times squared direction and a nonnegative pairwise
difference-square term. The already measured ordered Bethe roots are
stationary for the filled quantum targets, hence unique global
minimizer over all real arrays, not merely a local stationary state. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Real Finset Set
open scoped BigOperators

def yyLineSecond {n:ℕ}(r v:Fin n→ℝ)(t:ℝ):ℝ:=
    2*(∑i,2*(v i)^2/(1+(2*rootPath r v t i)^2))+
    (1/2)*(∑i,∑j,(v i-v j)^2/(1+(rootPath r v t i-rootPath r v t j)^2))

theorem yyLineFirst_jet {n:ℕ}(b r v:Fin n→ℝ)(t:ℝ):
    HasDerivAt (yyLineFirst b r v) (yyLineSecond r v t) t:=by
  have A(i:Fin n):HasDerivAt (fun s=>v i*arctan (2*rootPath r v s i))
      (2*(v i)^2/(1+(2*rootPath r v t i)^2)) t:=by
    convert ((atan_scaled_jet 2 _).comp t (rootPath_jet r v i t)).const_mul (v i) using 1
    · rfl
    · ring
  have B(i j:Fin n):HasDerivAt (fun s=>(v i-v j)*arctan (rootPath r v s i-rootPath r v s j))
      ((v i-v j)^2/(1+(rootPath r v t i-rootPath r v t j)^2)) t:=by
    convert ((Real.hasDerivAt_arctan _).comp t ((rootPath_jet r v i t).sub (rootPath_jet r v j t))).const_mul (v i-v j) using 1
    · rfl
    · simp only [Pi.sub_apply]
      ring
  have C:=HasDerivAt.fun_sum (u:=univ) (fun i _=>A i)
  have D:=HasDerivAt.fun_sum (u:=univ) (fun i _=>HasDerivAt.fun_sum (u:=univ) (fun j _=>B i j))
  unfold yyLineFirst yyLineSecond
  convert ((C.const_mul 2).add (D.const_mul (1/2))).sub_const (∑i,b i*v i) using 1

theorem yyLineSecond_pos {n:ℕ}(r v:Fin n→ℝ)(V:v≠0)(t:ℝ):
    0<yyLineSecond r v t:=by
  classical
  obtain ⟨i,I⟩:∃i,v i≠0:=by
    by_contra! E
    apply V
    funext j
    exact E j
  have A:0<∑j:Fin n,2*(v j)^2/(1+(2*rootPath r v t j)^2):=
    sum_pos' (fun _ _=>by positivity) ⟨i,mem_univ i,by positivity⟩
  have B:0≤∑i:Fin n,∑j:Fin n,(v i-v j)^2/(1+(rootPath r v t i-rootPath r v t j)^2):=
    sum_nonneg (fun i _=>sum_nonneg (fun j _=>by positivity))
  unfold yyLineSecond
  linarith

theorem yyLine_continuous {n:ℕ}(b r v:Fin n→ℝ):Continuous (fun t=>yyAction b (rootPath r v t)):=
  continuous_iff_continuousAt.mpr (fun t=>(yyLine_jet b r v t).continuousAt)

theorem yyLine_strict_convex {n:ℕ}(b r v:Fin n→ℝ)(V:v≠0):
    StrictConvexOn ℝ univ (fun t=>yyAction b (rootPath r v t)):=by
  apply strictConvexOn_univ_of_deriv2_pos (yyLine_continuous b r v)
  intro t
  change 0<deriv (deriv (fun t=>yyAction b (rootPath r v t))) t
  rw [show deriv (fun t=>yyAction b (rootPath r v t))=yyLineFirst b r v from
    funext (fun s=>(yyLine_jet b r v s).deriv),(yyLineFirst_jet b r v t).deriv]
  exact yyLineSecond_pos r v V t

theorem yy_strict_convex {n:ℕ}(b:Fin n→ℝ):StrictConvexOn ℝ univ (yyAction b):=by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ H a c A C S
  let v:=y-x
  have V:v≠0:=by
    intro E
    apply H
    exact (sub_eq_zero.mp E).symm
  have F:=yyLine_strict_convex b x v V
  have I:=F.2 (x:=0) (y:=1) (mem_univ _) (mem_univ _) (by norm_num) A C S
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at I
  have E0:rootPath x v 0=x:=by funext i;simp [rootPath]
  have E1:rootPath x v 1=y:=by funext i;simp [rootPath,v]
  have Ec:rootPath x v c=a•x+c•y:=by
    funext i
    change x i+c*(y i-x i)=a*x i+c*y i
    linear_combination -(x i)*S
  rw [E0,E1,Ec] at I
  exact I

def filledTarget(M:ℕ)(i:Fin (2*M)):ℝ:=π*((i.val:ℝ)-(M:ℝ)+1/2)

theorem measured_stationary(M:ℕ)(v:Fin (2*M)→ℝ):
    yyLineFirst (filledTarget M) (rootOrder (2*M)) v 0=0:=by
  rw [yyLineFirst_phase]
  have E:rootPath (rootOrder (2*M)) v 0=(rootOrder (2*M):Fin (2*M)→ℝ):=by
    funext i;simp [rootPath]
  rw [E]
  simp only [filledTarget,actual_consecutive_branch,sub_self,mul_zero,sum_const_zero]

theorem measured_unique_global_min(M:ℕ)(r:Fin (2*M)→ℝ)
    (E:r≠(rootOrder (2*M):Fin (2*M)→ℝ)):
    yyAction (filledTarget M) (rootOrder (2*M))<yyAction (filledTarget M) r:=by
  let r0:Fin (2*M)→ℝ:=rootOrder (2*M)
  let v:=r-r0
  let b:=filledTarget M
  have V:v≠0:=by intro H;exact E (sub_eq_zero.mp H)
  have D:StrictMono (yyLineFirst b r0 v):=
    strictMono_of_hasDerivAt_pos (yyLineFirst_jet b r0 v) (yyLineSecond_pos r0 v V)
  have Z:yyLineFirst b r0 v 0=0:=measured_stationary M v
  have L:StrictMonoOn (fun t=>yyAction b (rootPath r0 v t)) (Ici 0):=by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (yyLine_continuous b r0 v).continuousOn
    intro t ht
    rw [interior_Ici] at ht
    rw [(yyLine_jet b r0 v t).deriv]
    exact Z ▸ D ht
  have J:=L (a:=0) (b:=1) (by simp) (by norm_num) (by norm_num)
  have A:rootPath r0 v 0=r0:=by funext i;simp [rootPath]
  have B:rootPath r0 v 1=r:=by funext i;simp [rootPath,v]
  change yyAction b (rootPath r0 v 0)<yyAction b (rootPath r0 v 1) at J
  rw [A,B] at J
  exact J

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.yyLineFirst_jet
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.yy_strict_convex
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.measured_unique_global_min
