import AdS5CFT4.SUSY.AdSKosmannLorentz
/-! Actual Lorentz Kosmann action on the full regular patch, including
the x-dependent conformal KSE branch, with no leftover orbital term. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Kosmann
lemma lorentz_bx_comm(i j:Fin 4)(x:Boundary)(a:V4):
 lorentzSpin i j *ᵥ bx x a-bx x (lorentzSpin i j *ᵥ a)=
 (η j.castSucc*x j:ℝ) • (gLower i.castSucc *ᵥ a)-
 (η i.castSucc*x i:ℝ) • (gLower j.castSucc *ᵥ a):=by
 have H:=congrArg (fun G:M=>G *ᵥ a) (lorentz_comm_gamma i j (point x 0))
 simp only [Matrix.sub_mulVec,←Matrix.mulVec_mulVec,Matrix.smul_mulVec,
    gammaX_point_vec,zero_smul,add_zero,point_x] at H
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
 push_cast;exact H
lemma lorentz_direction(i j:Fin 4)(x:Boundary)(z:ℝ)(a b:V4):
 waveDirection a b x z (lorentz i j (point x z))=
 (z^(-1/2:ℝ):ℝ) • ((η i.castSucc*x i:ℝ) • (gLower j.castSucc *ᵥ a)-
   (η j.castSucc*x j:ℝ) • (gLower i.castSucc *ᵥ a)):=by
 have H:xPart (lorentz i j (point x z))=
   (η i.castSucc*x i:ℝ) • eaxis j-(η j.castSucc*x j:ℝ) • eaxis i:=by
  ext k;simp [xPart,lorentz,point_x,de,eaxis]
 rw [waveDirection,lorentz_rad,H,bx_linear_coord,bx_axis,bx_axis,zero_smul,zero_add]
theorem lorentz_lift {L z:ℝ}(hL:0<L)(hz:0<z)(i j:Fin 4)(x:Boundary)(a b:V4):
 actualLie L z (lorentz i j (point x z)) (lJet i j) (wave a b x z)
   (waveDirection a b x z (lorentz i j (point x z)))=
 wave (lorentzSpin i j *ᵥ a) (lorentzSpin i j *ᵥ b) x z:=by
 rw [actualLie_read hL hz,lorentz_spin,lorentz_direction,wave,wave]
 simp only [Matrix.mulVec_add,Matrix.mulVec_smul,smul_add,smul_sub,smul_smul]
 have H:lorentzSpin i j *ᵥ bx x a=
     bx x (lorentzSpin i j *ᵥ a)+(η j.castSucc*x j:ℝ) • (gLower i.castSucc *ᵥ a)-
     (η i.castSucc*x i:ℝ) • (gLower j.castSucc *ᵥ a):=by
  rw [add_sub_assoc,←lorentz_bx_comm i j x a];abel
 rw [H]
 simp only [smul_sub,smul_add,smul_smul]
 module
theorem lorentz_seed_chiral(i j:Fin 4)(a b:V4)(ha:rGamma *ᵥ a=a)(hb:rGamma *ᵥ b= -b):
 rGamma *ᵥ (lorentzSpin i j *ᵥ a)=lorentzSpin i j *ᵥ a ∧
 rGamma *ᵥ (lorentzSpin i j *ᵥ b)= -(lorentzSpin i j *ᵥ b):=by
 constructor
 · rw [Matrix.mulVec_mulVec,←lorentz_radial_comm,←Matrix.mulVec_mulVec,ha]
 · rw [Matrix.mulVec_mulVec,←lorentz_radial_comm,←Matrix.mulVec_mulVec,hb,Matrix.mulVec_neg]
#print axioms lorentz_bx_comm
#print axioms lorentz_lift
#print axioms lorentz_seed_chiral
end AdS5CFT4.SUSY.IIBSpin.Kosmann
