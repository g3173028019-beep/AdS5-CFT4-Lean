import AdS5CFT4.SUSY.KapustinWittenScalarCharges
/-! Distinct from the GL twist. Labastida–Lozano
hep-th/9702106 §2.1: Vafa–Witten identifies SU(2)'_L by
4 = 2_L ⊕ 2_L; the right spin factor is not twisted.
The complete invariant odd coefficient space and its actual
free on-shell actions are computed, not stipulated characters.
Complexified Euclidean spinors; interacting twisted variation
algebra remains separate. -/
noncomputable section
open scoped Matrix
namespace AdS5CFT4.SUSY.VafaWitten
open KapustinWitten
def spinVW(L:TwoMat):FourMat:=spinR L L
theorem spinVW_special(L:TwoMat)(s:special2 L):
 (spinVW L)ᴴ*spinVW L=1∧(spinVW L).det=1:=spinR_special L L s s
theorem spinVW_multiply(L R:TwoMat):spinVW L*spinVW R=spinVW (L*R):=spinR_multiply _ _ _ _
def fixedCoefficients(X Y Z W:TwoMat):Prop:=
 ∀L R,special2 L→special2 R→spinVW L*Matrix.fromBlocks X Y Z W=
 Matrix.fromBlocks X Y Z W*spinR L R
theorem fixed_read(X Y Z W:TwoMat):
 fixedCoefficients X Y Z W↔∀L R,special2 L→special2 R→
 L*X=X*L∧L*Y=Y*R∧L*Z=Z*L∧L*W=W*R:=by
 unfold fixedCoefficients
 constructor
 · intro h L R hl hr
   have E:=h L R hl hr
   simp only [spinVW,spinR,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
      add_zero,zero_add] at E
   exact Matrix.fromBlocks_inj.mp E
 · intro h L R hl hr
   rcases h L R hl hr with ⟨a,b,c,d⟩
   simp [spinVW,spinR,Matrix.fromBlocks_multiply,a,b,c,d]
theorem exactly_left_scalar_pair(X Y Z W:TwoMat):
 fixedCoefficients X Y Z W↔∃a b:ℂ,X=a • (1:TwoMat)∧Y=0∧Z=b • (1:TwoMat)∧W=0:=by
 rw [fixed_read]
 constructor
 · intro h
   have x:=same_spin_fixed X (fun L hl=>(h L 1 hl one_special).1)
   have z:=same_spin_fixed Z (fun L hl=>(h L 1 hl one_special).2.2.1)
   have y:Y= -Y:=by simpa using (h 1 (-1) one_special neg_special).2.1
   have w:W= -W:=by simpa using (h 1 (-1) one_special neg_special).2.2.2
   have yy:(2:ℂ) • Y=0:=by calc _=Y-(-Y):=by module
                                    _=0:=by rw [←y,sub_self]
   have ww:(2:ℂ) • W=0:=by calc _=W-(-W):=by module
                                    _=0:=by rw [←w,sub_self]
   exact ⟨X 0 0,Z 0 0,x,(smul_eq_zero.mp yy).resolve_left (by norm_num),z,
      (smul_eq_zero.mp ww).resolve_left (by norm_num)⟩
 · rintro ⟨a,b,rfl,rfl,rfl,rfl⟩ L R hl hr
   simp [Matrix.mul_smul,Matrix.smul_mul]
/-- Residual flavour rotations mix the two actually equivalent
left Weyl copies. They commute literally with the twisting action. -/
def flavourVW(F:TwoMat):FourMat:=Matrix.fromBlocks
 (F 0 0 • (1:TwoMat)) (F 0 1 • (1:TwoMat))
 (F 1 0 • (1:TwoMat)) (F 1 1 • (1:TwoMat))
theorem residual_commutes(L F:TwoMat):spinVW L*flavourVW F=flavourVW F*spinVW L:=by
 simp [spinVW,spinR,flavourVW,Matrix.fromBlocks_multiply,Matrix.mul_smul,Matrix.smul_mul]
def seed(u:Weyl)(a b:ℂ):RVector:=![a*u 0,a*u 1,b*u 0,b*u 1]
def scalarQ(u:Weyl)(a b:ℂ)(Ψ:Multiplet):Multiplet:=wedge (seed u a b) Ψ
theorem actual_pair_nilpotent(u:Weyl)(a b:ℂ)(Ψ:Multiplet):
 scalarQ u a b (scalarQ u a b Ψ)=0:=wedge_sq _ _
theorem actual_pair_independent(a b:ℂ)(h:∀u Ψ,scalarQ u a b Ψ=0):a=0∧b=0:=by
 have H:=h ![1,0] 1
 have E:seed ![1,0] a b=a • rBasis 0+b • rBasis 2:=by
  funext i;fin_cases i <;>simp [seed,rBasis]
 have ex:∀a b:ℂ,wedge (a • rBasis 0+b • rBasis 2) (1:Multiplet)=
    a • wedge (rBasis 0) 1+b • wedge (rBasis 2) 1:=by
  intro a b;unfold wedge;simp [mul_add,add_mul,smul_mul_assoc]
 rw [scalarQ,E,ex] at H
 have x:=congrArg (insert (rCovector 0)) H
 have z:=congrArg (insert (rCovector 2)) H
 simp only [map_add,map_smul,contract_one_particle,if_pos rfl,
   if_neg (show (0:Fin 4)≠2 by decide),if_neg (show (2:Fin 4)≠0 by decide),
   smul_zero,zero_add,add_zero,map_zero] at x z
 exact ⟨(smul_eq_zero.mp x).resolve_right one_ne_zero,
        (smul_eq_zero.mp z).resolve_right one_ne_zero⟩
#print axioms spinVW_special
#print axioms exactly_left_scalar_pair
#print axioms actual_pair_nilpotent
#print axioms actual_pair_independent
end AdS5CFT4.SUSY.VafaWitten
