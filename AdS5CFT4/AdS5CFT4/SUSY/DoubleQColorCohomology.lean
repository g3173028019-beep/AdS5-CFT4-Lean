import AdS5CFT4.SUSY.DoubleQColor
/-! The actual finite-color conjugation-fixed, graded-symmetric,
physical two-letter cochain sector. A commuting harmonic projection
and explicit primitive stay in that sector, so invariants do not
introduce spurious free Q-cohomology classes. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Matrix
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
def actualSU(N:ℕ):Set (Units (ColorMat N)):={g |
  (g:ColorMat N)ᴴ*(g:ColorMat N)=1 ∧ Matrix.det (g:ColorMat N)=1}
def colorPhysical{N:ℕ}(G:Set (Units (ColorMat N)))(v:ColorDouble N):Prop:=
 letterLift N cLeft v=0 ∧ letterLift N cRight v=0 ∧
 totalSwap N v=v ∧ ∀g∈G,gaugeAct g v=v
theorem preserve_color{N:ℕ}(G:Set (Units (ColorMat N)))(A:DOp)
 (hL:cLeft*A=A*cLeft)(hR:cRight*A=A*cRight)(hS:gradedSwap*A=A*gradedSwap)
 (v:ColorDouble N)(hv:colorPhysical G v):colorPhysical G (letterLift N A v):=by
 refine ⟨?_,?_,?_,?_⟩
 · have H:=LinearMap.congr_fun (lift_comm N cLeft A hL) v
   change letterLift N cLeft (letterLift N A v)=letterLift N A (letterLift N cLeft v) at H
   rw [H,hv.1,map_zero]
 · have H:=LinearMap.congr_fun (lift_comm N cRight A hR) v
   change letterLift N cRight (letterLift N A v)=letterLift N A (letterLift N cRight v) at H
   rw [H,hv.2.1,map_zero]
 · have H:=LinearMap.congr_fun (lift_swap_comm N A hS) v
   change totalSwap N (letterLift N A v)=letterLift N A (totalSwap N v) at H
   rw [H,hv.2.2.1]
 · intro g hg
   have H:=LinearMap.congr_fun (gauge_comm g A) v
   change gaugeAct g (letterLift N A v)=letterLift N A (gaugeAct g v) at H
   rw [H,hv.2.2.2 g hg]
theorem q_color_preserves{N:ℕ}(G:Set (Units (ColorMat N)))(v:ColorDouble N)(hv:colorPhysical G v):
 colorPhysical G (letterLift N qTwo v):=preserve_color G qTwo cLeft_q cRight_q gradedSwap_q v hv
theorem s_color_preserves{N:ℕ}(G:Set (Units (ColorMat N)))(v:ColorDouble N)(hv:colorPhysical G v):
 colorPhysical G (letterLift N sTwo v):=preserve_color G sTwo cLeft_s cRight_s gradedSwap_s v hv
theorem inv_color_preserves{N:ℕ}(G:Set (Units (ColorMat N)))(v:ColorDouble N)(hv:colorPhysical G v):
 colorPhysical G (letterLift N dInv v):=
 preserve_color G dInv (dDiag_comm _ _ cLeft_h) (dDiag_comm _ _ cRight_h)
    (dDiag_comm _ _ gradedSwap_h) v hv
theorem proj_color_preserves{N:ℕ}(G:Set (Units (ColorMat N)))(v:ColorDouble N)(hv:colorPhysical G v):
 colorPhysical G (letterLift N dProj v):=
 preserve_color G dProj (dDiag_comm _ _ cLeft_h) (dDiag_comm _ _ cRight_h)
    (dDiag_comm _ _ gradedSwap_h) v hv
theorem color_q_square(N:ℕ):letterLift N qTwo*letterLift N qTwo=0:=by
 rw [←lift_comp,qTwo_square,lift_zero]
theorem color_h_anticomm(N:ℕ):
 letterLift N qTwo*letterLift N sTwo+letterLift N sTwo*letterLift N qTwo=letterLift N hTwo:=by
 rw [←lift_comp,←lift_comp,←lift_add,hTwo_anticomm]
theorem color_inv_identity{N:ℕ}(v:ColorDouble N):
 letterLift N hTwo (letterLift N dInv v)+letterLift N dProj v=v:=by
 induction v using TensorProduct.induction_on with
 | zero=>simp
 | tmul u w=>
   rw [letterLift_read,letterLift_read,letterLift_read,←TensorProduct.add_tmul,dInv_identity,sub_add_cancel]
 | add u w hu hw=>
   simp only [map_add]
   calc _=(letterLift N hTwo (letterLift N dInv u)+letterLift N dProj u)+
       (letterLift N hTwo (letterLift N dInv w)+letterLift N dProj w):=by abel
        _=_:=by rw [hu,hw]
theorem color_proj_harmonic{N:ℕ}(v:ColorDouble N):letterLift N hTwo (letterLift N dProj v)=0:=by
 have E:letterLift N hTwo*letterLift N dProj=0:=by
  apply TensorProduct.ext'
  intro u w
  rw [Module.End.mul_apply,letterLift_read,letterLift_read,dProj_h_zero,TensorProduct.zero_tmul,LinearMap.zero_apply]
 exact LinearMap.congr_fun E v
theorem color_proj_closed{N:ℕ}(v:ColorDouble N):letterLift N qTwo (letterLift N dProj v)=0:=by
 have E:letterLift N qTwo*letterLift N dProj=0:=by
  apply TensorProduct.ext'
  intro u w
  rw [Module.End.mul_apply,letterLift_read,letterLift_read,dProj_q_zero,TensorProduct.zero_tmul,LinearMap.zero_apply]
 exact LinearMap.congr_fun E v
theorem color_proj_exact_zero{N:ℕ}(v:ColorDouble N):letterLift N dProj (letterLift N qTwo v)=0:=by
 have E:letterLift N dProj*letterLift N qTwo=0:=by
  apply TensorProduct.ext'
  intro u w
  rw [Module.End.mul_apply,letterLift_read,letterLift_read,dProj_exact_zero,TensorProduct.zero_tmul,LinearMap.zero_apply]
 exact LinearMap.congr_fun E v
theorem color_h_zero_proj{N:ℕ}(v:ColorDouble N)(h:letterLift N hTwo v=0):letterLift N dProj v=v:=by
 have E:=LinearMap.congr_fun (lift_comm N hTwo dInv (dDiag_comm _ _ rfl)) v
 change letterLift N hTwo (letterLift N dInv v)=letterLift N dInv (letterLift N hTwo v) at E
 rw [h,map_zero] at E
 have F:=color_inv_identity v
 rw [E,zero_add] at F
 exact F
theorem color_closed_decomp{N:ℕ}(v:ColorDouble N)(h:letterLift N qTwo v=0):
 v=letterLift N dProj v+letterLift N qTwo (letterLift N sTwo (letterLift N dInv v)):=by
 have C:=LinearMap.congr_fun (lift_comm N qTwo dInv (dDiag_comm _ _ qTwo_h)) v
 change letterLift N qTwo (letterLift N dInv v)=letterLift N dInv (letterLift N qTwo v) at C
 rw [h,map_zero] at C
 have E:=LinearMap.congr_fun (color_h_anticomm N) (letterLift N dInv v)
 change letterLift N qTwo (letterLift N sTwo (letterLift N dInv v))+
  letterLift N sTwo (letterLift N qTwo (letterLift N dInv v))=
  letterLift N hTwo (letterLift N dInv v) at E
 rw [C,map_zero,add_zero] at E
 rw [E,add_comm]
 exact (color_inv_identity v).symm
theorem color_physical_closed_decomp{N:ℕ}(G:Set (Units (ColorMat N)))(v:ColorDouble N)
 (hv:colorPhysical G v)(hq:letterLift N qTwo v=0):
 colorPhysical G (letterLift N dProj v) ∧ letterLift N hTwo (letterLift N dProj v)=0 ∧
 colorPhysical G (letterLift N sTwo (letterLift N dInv v)) ∧
 v=letterLift N dProj v+letterLift N qTwo (letterLift N sTwo (letterLift N dInv v)):=by
 exact ⟨proj_color_preserves G v hv,color_proj_harmonic v,
   s_color_preserves G _ (inv_color_preserves G v hv),color_closed_decomp v hq⟩
theorem color_closed_exact_iff{N:ℕ}(G:Set (Units (ColorMat N)))(v:ColorDouble N)
 (hv:colorPhysical G v)(hq:letterLift N qTwo v=0):
 letterLift N dProj v=0 ↔ ∃w:ColorDouble N,colorPhysical G w∧letterLift N qTwo w=v:=by
 constructor
 · intro H
   refine ⟨letterLift N sTwo (letterLift N dInv v),s_color_preserves G _ (inv_color_preserves G v hv),?_⟩
   have E:=color_closed_decomp v hq
   rw [H,zero_add] at E
   exact E.symm
 · rintro ⟨w,hw,H⟩
   rw [←H,color_proj_exact_zero]
theorem color_harmonic_unique{N:ℕ}(v w:ColorDouble N)
 (hv:letterLift N hTwo v=0)(hw:letterLift N hTwo w=0)
 (h:∃u:ColorDouble N,v=w+letterLift N qTwo u):v=w:=by
 obtain ⟨u,hu⟩:=h
 have E:=congrArg (letterLift N dProj) hu
 rw [map_add,color_proj_exact_zero,add_zero,color_h_zero_proj v hv,color_h_zero_proj w hw] at E
 exact E
#print axioms preserve_color
#print axioms color_q_square
#print axioms color_physical_closed_decomp
#print axioms color_closed_exact_iff
#print axioms color_harmonic_unique
end AdS5CFT4.SUSY.Singleton.IndexDifferential
