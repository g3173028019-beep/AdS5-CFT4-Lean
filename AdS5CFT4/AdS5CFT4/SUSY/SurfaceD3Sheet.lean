import AdS5CFT4.SUSY.SurfaceD3Wave
/-! All regular Lorentzian worldvolume coordinates of the actual
zero-F tilted Gukov–Witten D3 probe. The literal κ equation on
the actual previously checked AdS×S Killing-spinor family at
each sphere point is equivalent to the original constant
field-theory four-gamma projection. No small tilt approximation
or local-at-one-point rank argument. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY

def sphereTangent(φ0 ψ:ℝ):M:=τdir (equatorN (φ0-ψ)) (equatorP (φ0-ψ))
lemma actual_tangent_constant(φ0 ψ:ℝ):sphereTangent φ0 ψ=eqτ:=equator_gamma _
def surfacePacked(u t l y ψ:ℝ)(f:V16):V32:=
 packed f (gwBoundary t l (sinh u) y ψ) y
def surfacePreserved(u φ0:ℝ)(f:V16):Prop:=
 ∀t l y ψ:ℝ,0<y→surfaceκ u (y*cosh u) ψ (sphereTangent φ0 ψ) *ᵥ surfacePacked u t l y ψ f=
   surfacePacked u t l y ψ f

lemma sphere_KSE_on_probe{L:ℝ}(hL:0<L)(u t l y ψ φ0:ℝ)(hy:0<y)(f:V16)(i:Fin 5):
 packedSAt L f (gwBoundary t l (sinh u) y ψ) y (equatorN (φ0-ψ)) i+
 (1/2:ℂ) • (rrAt L (equatorN (φ0-ψ)) *ᵥ
   (GSAt (equatorN (φ0-ψ)) i *ᵥ surfacePacked u t l y ψ f))=0:=
 packed_sphere_patch hL hy _ _ _ (equatorN_unit _) (equator_chart _) i

lemma κ_wave_iff(u φ0 t l y ψ:ℝ)(hy:0<y)(f:V16):
 surfaceκ u (y*cosh u) ψ (sphereTangent φ0 ψ) *ᵥ surfacePacked u t l y ψ f=
 surfacePacked u t l y ψ f↔
 surfaceκ16 u ψ eqτ *ᵥ gwWave t l (sinh u) y ψ f=gwWave t l (sinh u) y ψ f:=by
 rw [actual_tangent_constant,surfacePacked,packed_gw t l (sinh u) y ψ hy,surface_κ_action u ψ (mul_pos hy (Real.cosh_pos u))]
 exact ⟨fun h=>left_inj_real h,congrArg left⟩
lemma parallelMinus_zero(f:V16):parallelMinus 0 0 f=f1Rminus f:=by
 simp [parallelMinus]
lemma wave_y1(u ψ:ℝ)(f:V16):gwWave 0 0 (sinh u) 1 ψ f=tiltedPlus (sinh u) ψ f+f1Rminus f:=by
 simp [gwWave,parallelMinus_zero]
lemma rpow_four_pos:(4:ℝ)^(1/2:ℝ)=2:=by rw [←Real.sqrt_eq_rpow];norm_num
lemma rpow_four_neg:(4:ℝ)^(-1/2:ℝ)=1/2:=by
 rw [show (-1/2:ℝ)= -(1/2:ℝ) by ring,Real.rpow_neg (by norm_num),rpow_four_pos];norm_num
lemma wave_y4(u ψ:ℝ)(f:V16):gwWave 0 0 (sinh u) 4 ψ f=
 (2:ℝ) • tiltedPlus (sinh u) ψ f+(1/2:ℝ) • f1Rminus f:=by
 rw [gwWave,rpow_four_pos,rpow_four_neg,parallelMinus_zero]

lemma two_radii(A:M16)(v w:V16)
 (h1:A *ᵥ (v+w)=v+w)(h4:A *ᵥ ((2:ℝ) • v+(1/2:ℝ) • w)=(2:ℝ) • v+(1/2:ℝ) • w):
 A *ᵥ v=v ∧ A *ᵥ w=w:=by
 let a:=A *ᵥ v-v
 let b:=A *ᵥ w-w
 have E1:a+b=0:=by
  unfold a b
  rw [Matrix.mulVec_add] at h1
  rw [show A *ᵥ v-v+(A *ᵥ w-w)=A *ᵥ v+A *ᵥ w-(v+w) by abel,h1,sub_self]
 have E4:(2:ℝ) • a+(1/2:ℝ) • b=0:=by
  unfold a b
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul] at h4
  rw [smul_sub,smul_sub]
  have E:(2:ℝ) • (A *ᵥ v)-(2:ℝ) • v+((1/2:ℝ) • (A *ᵥ w)-(1/2:ℝ) • w)=
    ((2:ℝ) • (A *ᵥ v)+(1/2:ℝ) • (A *ᵥ w))-((2:ℝ) • v+(1/2:ℝ) • w):=by abel
  rw [E,h4,sub_self]
 have H:(3/2:ℝ) • a=0:=by
  calc
   _=((2:ℝ) • a+(1/2:ℝ) • b)-(1/2:ℝ) • (a+b):=by module
   _=_:=by rw [E4,E1,smul_zero,sub_zero]
 have A0:a=0:=(smul_eq_zero.mp H).resolve_left (by norm_num)
 rw [A0,zero_add] at E1
 exact ⟨sub_eq_zero.mp A0,sub_eq_zero.mp E1⟩

theorem actual_surface_iff(u φ0:ℝ)(f:V16):surfacePreserved u φ0 f↔gwH16 *ᵥ f= -f:=by
 rw [←seedGate_eq]
 constructor
 · intro P
   have E1:surfaceκ16 u 0 eqτ *ᵥ (tiltedPlus (sinh u) 0 f+f1Rminus f)=
     tiltedPlus (sinh u) 0 f+f1Rminus f:=by
     simpa only [wave_y1] using (κ_wave_iff u φ0 0 0 1 0 (by norm_num) f).mp (P 0 0 1 0 (by norm_num))
   have E4:surfaceκ16 u 0 eqτ *ᵥ ((2:ℝ) • tiltedPlus (sinh u) 0 f+(1/2:ℝ) • f1Rminus f)=
     (2:ℝ) • tiltedPlus (sinh u) 0 f+(1/2:ℝ) • f1Rminus f:=by
     simpa only [wave_y4] using (κ_wave_iff u φ0 0 0 4 0 (by norm_num) f).mp (P 0 0 4 0 (by norm_num))
   obtain ⟨A,B⟩:=two_radii _ _ _ E1 E4
   apply (seed_all eqτ f).mpr
   exact ⟨(κ_plus_lift_fixed u 0 eqτ _ (rp_eig f)).mp A,
          (κ_minus_fixed u 0 eqτ _ (rm_eig f)).mp B⟩
 · intro H t l y ψ hy
   apply (κ_wave_iff u φ0 t l y ψ hy f).mpr
   have A:surfaceκ16 u ψ eqτ *ᵥ tiltedPlus (sinh u) ψ f=tiltedPlus (sinh u) ψ f:=
    (κ_plus_lift_fixed u ψ eqτ _ (rp_eig f)).mpr ((seed_all eqτ f).mp H).1
   have B:surfaceκ16 u ψ eqτ *ᵥ parallelMinus t l f=parallelMinus t l f:=
    (κ_minus_fixed u ψ eqτ _ (parallelMinus_eig t l f)).mpr (parallelMinus_gate t l f H)
   rw [gwWave,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,A,B]

/-- The exact bulk seed condition has the same sixteen-real
parameter space as the independently checked SYM P/S seed
family, using the actual Majorana real decomposition. -/
theorem surface_seed_real(u φ0:ℝ)(f:V16):surfacePreserved u φ0 f↔
 ∃a p:GWminus,f=MWjoin (a.val,p.val):=by
 rw [actual_surface_iff]
 constructor
 · intro H
   have HC:gwH16 *ᵥ majorana16 f= -(majorana16 f):=by
    rw [←H16_real,H,show majorana16 (-f)= -(majorana16 f) from MWconj.map_neg f]
   have A:mwReal f∈GWminus:=by
    rw [GWminus_cond]
    change gwH16 *ᵥ ((1/2:ℝ) • (f+majorana16 f))= -((1/2:ℝ) • (f+majorana16 f))
    rw [Matrix.mulVec_smul,Matrix.mulVec_add,H,HC,←neg_add,smul_neg]
   have B:mwImag f∈GWminus:=by
    rw [GWminus_cond]
    change gwH16 *ᵥ ((-Complex.I/2:ℂ) • (f-majorana16 f))= -((-Complex.I/2:ℂ) • (f-majorana16 f))
    rw [Matrix.mulVec_smul,Matrix.mulVec_sub,H,HC,neg_sub_neg,←smul_neg,neg_sub]
   exact ⟨⟨mwReal f,A⟩,⟨mwImag f,B⟩,(MW_recombine f).symm⟩
 · rintro ⟨a,p,rfl⟩
   unfold MWjoin
   rw [Matrix.mulVec_add,Matrix.mulVec_smul,(GWminus_cond a.val).mp a.property,(GWminus_cond p.val).mp p.property,
     smul_neg,←neg_add]
#print axioms sphere_KSE_on_probe
#print axioms actual_surface_iff
#print axioms surface_seed_real
end AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY
