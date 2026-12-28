import AdS5CFT4.Protected.IIBThreeFormSelectedMass
/-! The two signed mass towers are not merely roots of a scalar
indicial equation: the actual differential polynomial has two
distinct constant roots. For any sufficiently smooth external
field solving the original selected IIB equation, construct its
two first-order mode fields explicitly. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset Complex
open scoped BigOperators
def fadd(B C:Field):Field:=fun x I=>B x I+C x I
def fsub(B C:Field):Field:=fun x I=>B x I-C x I
lemma d5_add(B C:Field)(x:Chart)(I:Slot)(hB:smoothAt B x)(hC:smoothAt C x):
 d5 (fadd B C) x I=d5 B x I+d5 C x I:=by
 unfold d5
 have A(i:Idx):partDeriv (fun y=>fadd B C y (I.erase i)) x i=
 partDeriv (fun y=>B y (I.erase i)) x i+partDeriv (fun y=>C y (I.erase i)) x i:=by
   unfold fadd partDeriv;rw [fderiv_fun_add (hB _) (hC _)];rfl
 simp_rw [A,mul_add,Finset.sum_add_distrib]
lemma d5_sub(B C:Field)(x:Chart)(I:Slot)(hB:smoothAt B x)(hC:smoothAt C x):
 d5 (fsub B C) x I=d5 B x I-d5 C x I:=by
 unfold d5
 have A(i:Idx):partDeriv (fun y=>fsub B C y (I.erase i)) x i=
 partDeriv (fun y=>B y (I.erase i)) x i-partDeriv (fun y=>C y (I.erase i)) x i:=by
   unfold fsub partDeriv;rw [fderiv_fun_sub (hB _) (hC _)];rfl
 simp_rw [A,mul_sub,Finset.sum_sub_distrib]
lemma smooth_add(B C:Field)(x:Chart)(h:smoothAt B x)(g:smoothAt C x):smoothAt (fadd B C) x:=fun I=>(h I).add (g I)
lemma smooth_sub(B C:Field)(x:Chart)(h:smoothAt B x)(g:smoothAt C x):smoothAt (fsub B C) x:=fun I=>(h I).sub (g I)
lemma smooth_scale(c:ℂ)(B:Field)(x:Chart)(h:smoothAt B x):smoothAt (cscale c B) x:=fun I=>(h I).const_mul c
lemma mass_add(L:ℝ)(B C:Field)(x:Chart)(I:Slot)(hB:smoothAt B x)(hC:smoothAt C x):
 massOp L (fadd B C) x I=massOp L B x I+massOp L C x I:=by
 unfold massOp cscale starFieldA starA;rw [d5_add B C x Iᶜ hB hC];ring
lemma mass_sub(L:ℝ)(B C:Field)(x:Chart)(I:Slot)(hB:smoothAt B x)(hC:smoothAt C x):
 massOp L (fsub B C) x I=massOp L B x I-massOp L C x I:=by
 unfold massOp cscale starFieldA starA;rw [d5_sub B C x Iᶜ hB hC];ring
def mPlus(k:ℕ)(L:ℝ):ℂ:=((k:ℝ)+4)/L
def mMinus(k:ℕ)(L:ℝ):ℂ:= -(k:ℝ)/L
def gap(k:ℕ)(L:ℝ):ℂ:=mPlus k L-mMinus k L
def projPlus(k:ℕ)(L:ℝ)(B:Field):Field:=
 cscale (gap k L)⁻¹ (fsub (massOp L B) (cscale (mMinus k L) B))
def projMinus(k:ℕ)(L:ℝ)(B:Field):Field:=
 cscale (gap k L)⁻¹ (fsub (cscale (mPlus k L) B) (massOp L B))
lemma gap_ne(k:ℕ){L:ℝ}(h:0<L):gap k L≠0:=by
 unfold gap mPlus mMinus
 have E:((k:ℝ)+4)/L-(-(k:ℝ)/L)=(2*(k:ℝ)+4)/L:=by ring
 exact_mod_cast (show ((k:ℝ)+4)/L-(-(k:ℝ)/L)≠0 by rw [E];positivity)
lemma roots_sum(k:ℕ)(L:ℝ):mPlus k L+mMinus k L=(4/L:ℝ):=by unfold mPlus mMinus;push_cast;ring
lemma roots_prod(k:ℕ)(L:ℝ):mPlus k L*mMinus k L= -(eigenvalue k L:ℂ):=by unfold mPlus mMinus eigenvalue;push_cast;ring
theorem reconstruct(k:ℕ){L:ℝ}(hL:0<L)(B:Field)(x:Chart)(I:Slot):
 projPlus k L B x I+projMinus k L B x I=B x I:=by
 unfold projPlus projMinus cscale fsub
 rw [←mul_add]
 change (gap k L)⁻¹*_ =_
 field_simp [gap_ne k hL]
 unfold gap
 ring
theorem projected_modes(k:ℕ){L:ℝ}(hL:0<L)(B:Field)(x:Chart)(I:Slot)
 (hB:smoothAt B x)(hM:smoothAt (massOp L B) x)
 (poly:massOp L (massOp L B) x I-(4/L:ℝ)*massOp L B x I-(eigenvalue k L:ℂ)*B x I=0):
 massOp L (projPlus k L B) x I=mPlus k L*projPlus k L B x I ∧
 massOp L (projMinus k L B) x I=mMinus k L*projMinus k L B x I:=by
 have P:massOp L (massOp L B) x I-(mPlus k L+mMinus k L)*massOp L B x I+
   (mPlus k L*mMinus k L)*B x I=0:=by rw [roots_sum,roots_prod];linear_combination poly
 constructor
 · unfold projPlus
   rw [mass_op_scale L _ _ _ _ (smooth_sub _ _ _ hM (smooth_scale _ _ _ hB)),
      mass_sub L _ _ _ _ hM (smooth_scale _ _ _ hB),mass_op_scale L _ _ _ _ hB]
   unfold cscale fsub
   linear_combination (gap k L)⁻¹*P
 · unfold projMinus
   rw [mass_op_scale L _ _ _ _ (smooth_sub _ _ _ (smooth_scale _ _ _ hB) hM),
      mass_sub L _ _ _ _ (smooth_scale _ _ _ hB) hM,mass_op_scale L _ _ _ _ hB]
   unfold cscale fsub
   linear_combination -(gap k L)⁻¹*P
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.reconstruct
#print axioms AdS5CFT4.Protected.KK.ThreeForm.projected_modes
