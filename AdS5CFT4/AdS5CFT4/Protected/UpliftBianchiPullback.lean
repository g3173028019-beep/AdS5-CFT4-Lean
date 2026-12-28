import AdS5CFT4.Protected.UpliftScalarGradient
import AdS5CFT4.Protected.UpliftUnimodularCurrent
/-! # The (5 external, 1 angular) component of the actual five-form Bianchi identity

Cvetič et al., hep-th/0003103 eqs. (1)-(7), zero gauge field. Write epsilon₅=D dr∧dx¹…dx⁴
and the signed *_5dr=H dx¹…dx⁴. No simultaneous diagonalization of T and T' is assumed.
On radial and true angular coordinates (r,θ) the four constant spectator legs factor
off. exteriorSix is the coordinate alternating derivative over *all six* delete-one slots. -/
noncomputable section
namespace AdS5CFT4.Protected.Uplift
open BigOperators Matrix
def dArc (u v:Vec) (t:ℝ):Vec:=fun i=>deriv (fun s=>arc u v s i) t
lemma dArc_zero (u v:Vec):dArc u v 0=v:=funext (fun i=>(arc_velocity u v i).deriv)
def eRad (g:ℝ) (D:ℝ→ℝ) (T:ℝ→Mat) (u v:Vec) (r t:ℝ):ℝ:=
  -g*D r*U (T r) (arc u v t)
def eAng (g:ℝ) (H:ℝ→ℝ) (T:ℝ→Mat) (u v:Vec) (r t:ℝ):ℝ:=
  g⁻¹*read (current H T r) (dArc u v t) (arc u v t)
def deleteFive (g:ℝ) (D H:ℝ→ℝ) (T:ℝ→Mat) (u v:Vec) (i:Fin 6) (x:Fin 6→ℝ):ℝ:=
  if i=0 then eAng g H T u v (x 0) (x 1)
  else if i=1 then eRad g D T u v (x 0) (x 1)
  else 0
def exteriorSix (g:ℝ) (D H:ℝ→ℝ) (T:ℝ→Mat) (u v:Vec) (x:Fin 6→ℝ):ℝ:=
  ∑ i:Fin 6,(-1:ℝ)^(i:ℕ)*deriv
    (fun s=>deleteFive g D H T u v i (Function.update x i s)) (x i)
lemma delete_components (g:ℝ) (D H:ℝ→ℝ) (T:ℝ→Mat) (u v:Vec) (x:Fin 6→ℝ):
    exteriorSix g D H T u v x=
      deriv (fun r=>eAng g H T u v r (x 1)) (x 0)-deriv (fun t=>eRad g D T u v (x 0) t) (x 1):=by
  simp [exteriorSix,Fin.sum_univ_succ,deleteFive,Function.update_apply,sub_eq_add_neg]
lemma read_time {A:ℝ→Mat} {r:ℝ} (g:regular A r) (v u:Vec):
    HasDerivAt (fun s=>read (A s) v u) (read (dotT A r) v u) r:=by
  simp_rw [read_expand]
  exact HasDerivAt.fun_sum (fun i _=>HasDerivAt.fun_sum
    (fun j _=>(((g i j).hasDerivAt.const_mul (v i)).mul_const (u j))))
def liftResidual (g:ℝ) (D H:ℝ→ℝ) (T:ℝ→Mat) (r:ℝ):Mat:=
  g⁻¹ • dotT (current H T) r+(2*g*D r) • shapeTensor (T r)
theorem actual_exterior (g:ℝ) (D H:ℝ→ℝ) (T:ℝ→Mat) (u v:Vec) (x:Fin 6→ℝ)
    (p:x 1=0) (symm:(T (x 0)).IsSymm) (d:regular (current H T) (x 0)):
    exteriorSix g D H T u v x=read (liftResidual g D H T (x 0)) v u:=by
  rw [delete_components,p];simp only [eAng,eRad,arc_zero,dArc_zero]
  rw [((read_time d v u).const_mul g⁻¹).deriv,
    ((angular_gradient symm u v).const_mul (-g*D (x 0))).deriv, liftResidual,read_matrix];ring
lemma freeTrace_linear (a b:ℝ) (A B:Mat):
    freeTrace (a • A+b • B)=a • freeTrace A+b • freeTrace B:=by
  unfold freeTrace;simp only [trace_add,trace_smul,smul_eq_mul]
  ext i j;simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
lemma linear_resolved (g d:ℝ) (P F:Mat) (hg:g≠0) (z:P.trace=0):
    freeTrace (g⁻¹ • P+(2*g*d) • F)=0 ↔ P=(-2*g^2*d) • freeTrace F:=by
  have p:freeTrace P=P:=by simp [freeTrace,z]
  rw [freeTrace_linear,p];constructor
  · intro h;have e:=congrArg (fun A:Mat=>g • A) h
    simp only [smul_add,smul_smul,mul_inv_cancel₀ hg,one_smul,smul_zero] at e
    calc
      P= -((g*(2*g*d)) • freeTrace F):=eq_neg_of_add_eq_zero_left e
      _=(-2*g^2*d) • freeTrace F:=by rw [←neg_smul];congr 1;ring
  · intro h;rw [h,smul_smul,←add_smul]
    have k:g⁻¹*(-2*g^2*d)+2*g*d=0:=by field_simp;ring
    rw [k,zero_smul]
def radialPoint (r:ℝ):Fin 6→ℝ:=fun i=>if i=0 then r else 0
/-- Pointwise equivalence of the *actual* ten-dimensional electric six-form slot, at
every point and tangent of S⁵, with the nonlinear matrix scalar equation. The
trace part is removed by an independently differentiated unit determinant. -/
theorem all_angles_bianchi {g r:ℝ} (D H:ℝ→ℝ) {T:ℝ→Mat} (hg:g≠0)
    (symm:(T r).IsSymm) (c:∀ s,regular T s) (vol:∀ s,(T s).det=1)
    (d:regular (current H T) r):
    (∀ u,isSphere u→∀ v,tangent u v→exteriorSix g D H T u v (radialPoint r)=0) ↔
      dotT (current H T) r=(-2*g^2*D r) • freeTrace (shapeTensor (T r)):=by
  have h0:radialPoint r 0=r:=by simp [radialPoint]
  have h1:radialPoint r 1=0:=by simp [radialPoint]
  have eq (u v:Vec):exteriorSix g D H T u v (radialPoint r)=read (liftResidual g D H T r) v u:=by
    simpa only [h0] using actual_exterior g D H T u v (radialPoint r) h1 (h0.symm ▸ symm) (h0.symm ▸ d)
  simp_rw [eq];change angularZero _ ↔ _
  rw [all_angular_iff,liftResidual,linear_resolved g _ _ _ hg (literal_current_divergence H c vol d)]
end AdS5CFT4.Protected.Uplift
#print axioms AdS5CFT4.Protected.Uplift.actual_exterior
#print axioms AdS5CFT4.Protected.Uplift.all_angles_bianchi
