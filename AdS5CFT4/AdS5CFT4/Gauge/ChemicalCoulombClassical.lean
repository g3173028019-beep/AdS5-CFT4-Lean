import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
/-! Selected real Hermitian diagonal subsector of flat finite-color
N=4 SYM. Fields are spatially homogeneous (a finite periodic flat
volume can regulate the infinite spatial factor), gauge field zero,
all unused scalars/velocities zero. Color trace convention is the
original canonical 1/g² scalar kinetic term. This is a genuine
classical grand-Hamiltonian instability, not a theorem about the
complete interacting quantum ensemble. -/
noncomputable section
namespace AdS5CFT4.Gauge.ChemicalCoulomb
open Matrix Real Finset
open scoped BigOperators
abbrev Color(N:ℕ):=Matrix (Fin N) (Fin N) ℝ
def field {N:ℕ}(x:Fin N→ℝ):Color N:=diagonal x
def crossTrace {N:ℕ}(x y:Fin N→ℝ):ℝ:=(field x*field y).trace
def comm {N:ℕ}(X Y:Color N):Color N:=X*Y-Y*X
theorem actual_diagonal_commute{N:ℕ}(x y:Fin N→ℝ):comm (field x) (field y)=0:=by
  unfold comm field
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
  have H:(fun i=>x i*y i)=(fun i=>y i*x i):=funext fun i=>mul_comm _ _
  rw [H,sub_self]
theorem actual_cross_trace{N:ℕ}(x y:Fin N→ℝ):crossTrace x y=∑i,x i*y i:=by
  unfold crossTrace field
  rw [diagonal_mul_diagonal,trace_diagonal]
theorem tracefree_field{N:ℕ}(x:Fin N→ℝ)(h:∑i,x i=0):(field x).trace=0:=by
  unfold field;rw [trace_diagonal,h]

def rotate1 {N:ℕ}(x y:Fin N→ℝ)(s:ℝ)(i:Fin N):ℝ:=cos s*x i-sin s*y i
def rotate2 {N:ℕ}(x y:Fin N→ℝ)(s:ℝ)(i:Fin N):ℝ:=sin s*x i+cos s*y i
theorem actual_R_rotation {N:ℕ}(x y:Fin N→ℝ)(i:Fin N):
    HasDerivAt (fun s=>rotate1 x y s i) (-y i) 0 ∧
    HasDerivAt (fun s=>rotate2 x y s i) (x i) 0:=by
  constructor
  · have H:=((hasDerivAt_cos (0:ℝ)).mul_const (x i)).sub ((hasDerivAt_sin 0).mul_const (y i))
    change HasDerivAt (fun t=>rotate1 x y t i) _ 0 at H
    simpa only [sin_zero,cos_zero,zero_mul,one_mul,neg_zero,zero_sub] using H
  · have H:=((hasDerivAt_sin (0:ℝ)).mul_const (x i)).add ((hasDerivAt_cos 0).mul_const (y i))
    change HasDerivAt (fun t=>rotate2 x y t i) _ 0 at H
    simpa only [sin_zero,cos_zero,zero_mul,one_mul,neg_zero,add_zero] using H

def kinetic {N:ℕ}(g:ℝ)(p q:Fin N→ℝ):ℝ:=(crossTrace p p+crossTrace q q)/(2*g^2)
def charge {N:ℕ}(g:ℝ)(x y p q:Fin N→ℝ):ℝ:=(crossTrace x q-crossTrace y p)/g^2
def grand {N:ℕ}(g μ:ℝ)(x y p q:Fin N→ℝ):ℝ:=kinetic g p q-μ*charge g x y p q
theorem actual_R_Noether_pair {N:ℕ}(g:ℝ)(x y p q:Fin N→ℝ):
    (((field p*field (fun i=> -y i)).trace)+((field q*field x).trace))/g^2=
      charge g x y p q:=by
  change (crossTrace p (fun i=> -y i)+crossTrace q x)/g^2=_
  unfold charge
  simp_rw [actual_cross_trace]
  have A:(∑i,p i*(-y i))= -(∑i,y i*p i):=by rw [←sum_neg_distrib];apply sum_congr rfl;intro i _;ring
  have B:(∑i,q i*x i)=(∑i,x i*q i):=by apply sum_congr rfl;intro i _;ring
  rw [A,B];ring
theorem actual_grand_square {N:ℕ}(g μ:ℝ)(x y p q:Fin N→ℝ):
    grand g μ x y p q=
      (∑i,((p i+μ*y i)^2+(q i-μ*x i)^2-μ^2*((x i)^2+(y i)^2)))/(2*g^2):=by
  by_cases hg:g=0
  · simp [grand,kinetic,charge,hg]
  unfold grand kinetic charge
  simp_rw [actual_cross_trace]
  have E(i:Fin N): (p i+μ*y i)^2+(q i-μ*x i)^2-μ^2*((x i)^2+(y i)^2)=
      p i*p i+q i*q i-2*μ*(x i*q i-y i*p i):=by ring
  simp_rw [E,sum_sub_distrib,sum_add_distrib,←mul_sum,sum_sub_distrib]
  field_simp [hg] <;>ring

def rootDiag(n:ℕ):Fin (n+2)→ℝ:=Fin.cases 1 (Fin.cases (-1) (fun _=>0))
theorem actual_tracefree_root(n:ℕ): (∑i:Fin (n+2),rootDiag n i)=0:=by
  simp [rootDiag,Fin.sum_univ_succ]
theorem actual_root_norm(n:ℕ):(∑i:Fin (n+2),(rootDiag n i)^2)=2:=by
  norm_num [rootDiag,Fin.sum_univ_succ]

theorem actual_trial_tracefree(n:ℕ)(R μ:ℝ):
    (field (fun i=>R*rootDiag n i)).trace=0 ∧
    (field (fun i=>μ*R*rootDiag n i)).trace=0:=by
  unfold field
  simp_rw [trace_diagonal,←mul_sum,actual_tracefree_root,mul_zero]
  simp
theorem actual_trial_grand(n:ℕ){g:ℝ}(hg:g≠0)(μ R:ℝ):
    grand g μ (fun i=>R*rootDiag n i) (fun _=>0) (fun _=>0)
      (fun i=>μ*R*rootDiag n i)= -μ^2*R^2/g^2:=by
  rw [actual_grand_square]
  have E:∀i:Fin (n+2),((0:ℝ)+μ*0)^2+(μ*R*rootDiag n i-μ*(R*rootDiag n i))^2-
      μ^2*((R*rootDiag n i)^2+(0:ℝ)^2)=(-μ^2*R^2)*(rootDiag n i)^2:=by intro i;ring
  simp_rw [E]
  rw [←mul_sum,actual_root_norm]
  field_simp [hg] <;>ring

theorem flat_grand_unbounded(n:ℕ){g μ:ℝ}(hg:0<g)(hμ:μ≠0)(B:ℝ):
    ∃R,0<R ∧ grand g μ (fun i=>R*rootDiag n i) (fun _=>0) (fun _=>0)
        (fun i=>μ*R*rootDiag n i)<B:=by
  let R:=1+sqrt ((max (-B) 0+1)*g^2/μ^2)
  have T:0<(max (-B) 0+1)*g^2/μ^2:=by positivity
  have R0:0<R:=by unfold R;positivity
  have S:R^2>(max (-B) 0+1)*g^2/μ^2:=by
    have G:=sq_sqrt T.le
    unfold R
    nlinarith [sqrt_nonneg ((max (-B) 0+1)*g^2/μ^2)]
  refine ⟨R,R0,?_⟩
  rw [actual_trial_grand n hg.ne']
  have μ0:0<μ^2:=sq_pos_of_ne_zero hμ
  have g0:0<g^2:=sq_pos_of_pos hg
  have H: (max (-B) 0+1)*g^2<μ^2*R^2:=(div_lt_iff₀ μ0).mp S |>.trans_eq (by ring)
  apply (div_lt_iff₀ g0).2
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left (-B) 0) g0.le]
#print axioms actual_diagonal_commute
#print axioms actual_R_rotation
#print axioms actual_R_Noether_pair
#print axioms actual_grand_square
#print axioms actual_trial_grand
#print axioms flat_grand_unbounded
end AdS5CFT4.Gauge.ChemicalCoulomb
