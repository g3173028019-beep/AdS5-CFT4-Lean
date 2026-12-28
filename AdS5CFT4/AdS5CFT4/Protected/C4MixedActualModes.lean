import AdS5CFT4.Protected.C4MixedSelfDual
import AdS5CFT4.Protected.C4MixedBianchi
/-! Actual nonzero selected pure RR C4 solutions. The preceding
Hodge equations did not assume existence of an external mode:
both independent four-dimensional Lorentz chiral projectors
now give nonzero radial solutions. Real C² regularity of the
actual chosen angular forms and external radial powers is
checked for the original five-form Bianchi identity. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.C4
open ThreeForm Finset Complex
open InternalTwo (sphereMap modeForm angularField internalForm slotVec2 Zx Ax Bx omegaCam omegaCam_read
 signedField signedCurl signed_smooth sampleSlot sampleCard signed_nonzero)
open AdS5CFT4.Moduli.IIB.RR (FChart stereo den δdot den_pos)
open scoped BigOperators
lemma sphere_smooth3:ContDiff ℝ 3 sphereMap:=by
 apply contDiff_pi.mpr;intro i
 refine Fin.cases ?_ (fun j=>?_) i
 · change ContDiff ℝ 3 (fun y:FChart=>1-2/den y)
   unfold den δdot;fun_prop (disch:=first | exact fun y=>(den_pos y).ne' | positivity)
 · change ContDiff ℝ 3 (fun y:FChart=>2*y j/den y)
   unfold den δdot;fun_prop (disch:=first | exact fun y=>(den_pos y).ne' | positivity)
lemma angular_smooth2(n:ℕ):∀y:Chart,smooth2 (angularField n) y:=by
 intro y I
 have hs:ContDiff ℝ 2 sphereMap:=sphere_smooth3.of_le (by norm_num)
 have hd:ContDiff ℝ 2 (fderiv ℝ sphereMap):=sphere_smooth3.fderiv_right (by norm_num)
 let X:=sphereMap
 let P:=fun y:Chart=>fderiv ℝ sphereMap y (slotVec2 I 0)
 let Q:=fun y:Chart=>fderiv ℝ sphereMap y (slotVec2 I 1)
 have hp:ContDiff ℝ 2 P:=hd.clm_apply contDiff_const
 have hq:ContDiff ℝ 2 Q:=hd.clm_apply contDiff_const
 have E:(fun y=>angularField n y I)=fun y=>
   (Zx (X y))^n*(Zx (X y)*(Ax (P y)*Bx (Q y)-Ax (Q y)*Bx (P y))-
   Zx (P y)*(Ax (X y)*Bx (Q y)-Ax (Q y)*Bx (X y))+
   Zx (Q y)*(Ax (X y)*Bx (P y)-Ax (P y)*Bx (X y))):=by
    funext t
    unfold angularField internalForm modeForm
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply,smul_eq_mul]
    have V:Matrix.vecCons (sphereMap t) ((fderiv ℝ sphereMap t) ∘ slotVec2 I)=![X t,P t,Q t]:=by
      funext i;fin_cases i <;>rfl
    rw [V,omegaCam_read]
 rw [E]
 have hx:ContDiff ℝ 2 X:=hs
 have A:ContDiff ℝ 2 (fun y=>Zx (X y)):=Zx.contDiff.comp hx
 have B:ContDiff ℝ 2 (fun y=>Zx (P y)):=Zx.contDiff.comp hp
 have C:ContDiff ℝ 2 (fun y=>Zx (Q y)):=Zx.contDiff.comp hq
 have D:ContDiff ℝ 2 (fun y=>Ax (X y)):=Ax.contDiff.comp hx
 have E':ContDiff ℝ 2 (fun y=>Ax (P y)):=Ax.contDiff.comp hp
 have F:ContDiff ℝ 2 (fun y=>Ax (Q y)):=Ax.contDiff.comp hq
 have G:ContDiff ℝ 2 (fun y=>Bx (X y)):=Bx.contDiff.comp hx
 have H:ContDiff ℝ 2 (fun y=>Bx (P y)):=Bx.contDiff.comp hp
 have K:ContDiff ℝ 2 (fun y=>Bx (Q y)):=Bx.contDiff.comp hq
 exact ((A.pow n).mul (((A.mul ((E'.mul K).sub (F.mul H))).sub (B.mul ((D.mul K).sub (F.mul G)))).add
    (C.mul ((D.mul H).sub (E'.mul G))))).contDiffAt
lemma signed_smooth2(n:ℕ)(c:Bool)(y:Chart):smooth2 (signedField n c) y:=by
 cases c
 · exact angular_smooth2 n y
 · intro I
   exact Complex.conjCLE.contDiff.contDiffAt.comp y (angular_smooth2 n y I)
lemma radial_smooth2(d:ℝ)(v:Coeff)(x:Chart)(hx:0<x 4):smooth2 (radialMode d v) x:=by
 intro I
 by_cases H:isBoundary I
 · unfold radialMode;simp only [H,if_true]
   let p:Chart→L[ℝ] ℝ:=ContinuousLinearMap.proj 4
   have H:ContDiffAt ℝ 2 (fun z:ℝ=>z^d) (x 4):=Real.contDiffAt_rpow_const_of_ne hx.ne'
   have G:ContDiffAt ℝ 2 (fun y:Chart=>(((y 4)^d:ℝ):ℂ)) x:=Complex.ofRealCLM.contDiff.contDiffAt.comp x (H.comp x p.contDiff.contDiffAt)
   exact G.mul contDiffAt_const
 · unfold radialMode;simp only [H,if_false];exact contDiffAt_const
def branch(n:ℕ)(c:Bool)(L:ℝ)(plus:Bool):Field:=
 if plus then radialMode (rrMass n c L*L) (chirPlus sample) else radialMode (-rrMass n c L*L) (chirMinus sample)
theorem branch_nonzero{L:ℝ}(hL:0<L)(n:ℕ)(c plus:Bool)(x:Chart)(hx:0<x 4):
 branch n c L plus x {0,1}≠0:=by
 cases plus
 · unfold branch radialMode
   simp only [Bool.false_eq_true,if_false,sample_boundary,if_true,sample_nonzero.2]
   exact mul_ne_zero (by exact_mod_cast (Real.rpow_pos_of_pos hx _).ne') (by norm_num)
 · unfold branch radialMode
   simp only [if_true,sample_boundary,sample_nonzero.1]
   exact mul_ne_zero (by exact_mod_cast (Real.rpow_pos_of_pos hx _).ne') (by norm_num)
theorem original_solution{L:ℝ}(hL:0<L)(n:ℕ)(c plus:Bool)(x y:Chart)(hx:0<x 4)(I J:Slot):
 d10 (potential (branch n c L plus) (signedField n c)) (x,y) I J=
 originalStar L (branch n c L plus) (signedField n c) (x,y) I J ∧
 d10 (fieldStrength (branch n c L plus) (signedField n c)) (x,y) I J=0:=by
 have M:∀I:Slot,I.card=2→massOp L (branch n c L plus) x I=(-signedCurl n c L:ℝ)*branch n c L plus x I:=by
   cases plus
   · exact minus_mode hL (rrMass n c L) sample x hx
   · exact plus_mode hL (rrMass n c L) sample x hx
 have B:smooth2 (branch n c L plus) x:=by cases plus <;>exact radial_smooth2 _ _ x hx
 have W:=signed_smooth2 n c y
 have H:smoothAt (branch n c L plus) x:=fun I=>(B I).differentiableAt (by norm_num)
 rw [original_F5 _ _ _ _ _ H (signed_smooth n c y)]
 exact ⟨selfdual_all_points hL n c _ x y hx M I J,actual_Bianchi _ _ _ I J B W⟩
end AdS5CFT4.Protected.KK.C4
#print axioms AdS5CFT4.Protected.KK.C4.angular_smooth2
#print axioms AdS5CFT4.Protected.KK.C4.branch_nonzero
#print axioms AdS5CFT4.Protected.KK.C4.original_solution
