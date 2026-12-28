import AdS5CFT4.SUSY.SurfaceD3Equator
/-! Actual normalized D3 volume on the flat Gukov–Witten surface
probe in Lorentzian Poincare AdS5×S5, unit radius. The existing
Localization.SurfaceProbe.vel embedding has bulk coordinates
z=ρ/cosh u, x⊥=ρ tanh u (cosψ,sinψ), internal φ=φ₀−ψ.
Its orthonormal frame pullback is Γ₀,Γ₁ scaled cosh u/ρ;
radial γ=(Γ_r+sinh u Γ_n)/ρ; angular
γ=sinh u Γ_m−Γ_internal. The continuation of its first
parallel direction alone is Lorentzian. Physical zero-F D3
κ input: Drukker–Gomis–Matsuura arXiv:0805.4199 App.C.8–12. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY

def an(ψ:ℝ):M:=(cos ψ:ℂ) • gLower 2+(sin ψ:ℂ) • gLower 3
def am(ψ:ℝ):M:=(-(sin ψ:ℂ)) • gLower 2+(cos ψ:ℂ) • gLower 3
def surfaceMetric(u ρ:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
 diagonal (fun i=>if i=0 then -(cosh u/ρ)^2 else if i=3 then cosh u^2 else (cosh u/ρ)^2)
def surfaceVolume(u ρ ψ:ℝ)(τs:M):M32:=
 ((cosh u/ρ:ℝ):ℂ) • GALower 0*
 ((cosh u/ρ:ℝ):ℂ) • GALower 1*
 ((1/ρ:ℝ):ℂ) • oddA (rGamma+(sinh u:ℂ) • an ψ)*
 ((sinh u:ℂ) • oddA (am ψ)-oddS τs)
def surfaceκ(u ρ ψ:ℝ)(τs:M):M32:=
 (-Complex.I/(Real.sqrt (-Matrix.det (surfaceMetric u ρ)):ℂ)) • surfaceVolume u ρ ψ τs
def ep:M16:=aK (gLower 0*gLower 1)
def ar:M16:=aK rGamma
def n16(ψ:ℝ):M16:=aK (an ψ)
def m16(ψ:ℝ):M16:=aK (am ψ)
def k16(τs:M):M16:=sK τs
def raw(σ ψ:ℝ)(τs:M):M16:=
 ep*(ar+(σ:ℂ) • n16 ψ)*(k16 τs-(Complex.I*(σ:ℂ)) • m16 ψ)
def surfaceκ16(u ψ:ℝ)(τs:M):M16:=((cosh u:ℂ)^2)⁻¹ • raw (sinh u) ψ τs

theorem surface_det(u ρ:ℝ):Matrix.det (surfaceMetric u ρ)= -(cosh u^8/ρ^6):=by
 rw [surfaceMetric,Matrix.det_diagonal]
 norm_num [Fin.prod_univ_succ]
 ring
lemma surface_sqrt(u:ℝ){ρ:ℝ}(hρ:0<ρ):
 √(-Matrix.det (surfaceMetric u ρ))=cosh u^4/ρ^3:=by
 rw [surface_det,neg_neg,show cosh u^8/ρ^6=(cosh u^4/ρ^3)^2 by ring,Real.sqrt_sq (by positivity)]
lemma κ_unscaled(u ψ:ℝ){ρ:ℝ}(hρ:0<ρ)(τs:M):
 surfaceκ u ρ ψ τs=
 ((cosh u:ℂ)^2)⁻¹ •
 ((-Complex.I) • (GALower 0*GALower 1*oddA (rGamma+(sinh u:ℂ) • an ψ)*
 ((sinh u:ℂ) • oddA (am ψ)-oddS τs))) :=by
 rw [surfaceκ,surface_sqrt u hρ,surfaceVolume]
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
 have E:(ρ:ℂ)≠0:=by exact_mod_cast hρ.ne'
 have F:(Real.cosh u:ℂ)≠0:=by exact_mod_cast (Real.cosh_pos u).ne'
 have H:((-Complex.I/((cosh u^4/ρ^3:ℝ):ℂ))*
   ((cosh u/ρ:ℝ):ℂ)*((cosh u/ρ:ℝ):ℂ)*((1/ρ:ℝ):ℂ))=
    ((cosh u:ℂ)^2)⁻¹*(-Complex.I):=by
  push_cast
  field_simp [E,F]
 have J:(-Complex.I / ↑(cosh u ^ 4 / ρ ^ 3) * (↑(1 / ρ) * (↑(cosh u / ρ) * ↑(cosh u / ρ))))=
    ((cosh u:ℂ)^2)⁻¹*(-Complex.I):=by
  calc
   _=(-Complex.I/((cosh u^4/ρ^3:ℝ):ℂ))*((cosh u/ρ:ℝ):ℂ)*((cosh u/ρ:ℝ):ℂ)*((1/ρ:ℝ):ℂ):=by ring
   _=_:=H
 rw [J]
lemma mixed_left(A B:M)(v:V16):
 (oddA A*oddS B) *ᵥ left v=left ((-Complex.I) • ((aK A*sK B) *ᵥ v)):=by
 rw [oddA,oddS,Matrix.fromBlocks_multiply]
 ext p;rcases p with p|p <;>
 simp [left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,mul_smul_comm,Matrix.smul_apply,Finset.mul_sum,
  mul_assoc,←Finset.mul_sum]
lemma even_left(A:M)(v:V16):evenA A *ᵥ left v=left (aK A *ᵥ v):=equalBlock_left _ _
lemma left_sub(v w:V16):left (v-w)=left v-left w:=by rw [sub_eq_add_neg,left_add,left_neg,sub_eq_add_neg]
lemma raw_action(σ ψ:ℝ)(τs:M)(v:V16):
 ((-Complex.I) • (GALower 0*GALower 1*oddA (rGamma+(σ:ℂ) • an ψ)*
 ((σ:ℂ) • oddA (am ψ)-oddS τs))) *ᵥ left v=left (raw σ ψ τs *ᵥ v):=by
 rw [Matrix.smul_mulVec,GALower_odd,GALower_odd,aa,ea,mul_sub,mul_smul_comm,
    Matrix.sub_mulVec,Matrix.smul_mulVec,aa,even_left,mixed_left,←left_smul,←left_sub,←left_smul]
 apply congrArg left
 have E:aK (gLower 0*gLower 1*(rGamma+(σ:ℂ) • an ψ))=ep*(ar+(σ:ℂ) • n16 ψ):=by
  rw [←aK_mul,aK_add,aK_smul]
  rfl
 rw [←aK_mul (gLower 0*gLower 1*(rGamma+(σ:ℂ) • an ψ)) (am ψ),E,raw]
 change (-Complex.I) • ((σ:ℂ) • ((ep*(ar+(σ:ℂ) • n16 ψ)*m16 ψ) *ᵥ v)-
  (-Complex.I) • ((ep*(ar+(σ:ℂ) • n16 ψ)*k16 τs) *ᵥ v))=_
 rw [mul_sub,mul_smul_comm,Matrix.sub_mulVec,Matrix.smul_mulVec,smul_sub,smul_smul,smul_smul,
  show (-Complex.I)*(-Complex.I)=(-1:ℂ) by rw [neg_mul,mul_neg,neg_neg,Complex.I_mul_I],neg_one_smul,sub_neg_eq_add]
 module
theorem surface_κ_action(u ψ:ℝ){ρ:ℝ}(hρ:0<ρ)(τs:M)(v:V16):
 surfaceκ u ρ ψ τs *ᵥ left v=left (surfaceκ16 u ψ τs *ᵥ v):=by
 rw [κ_unscaled u ψ hρ,surfaceκ16,Matrix.smul_mulVec,raw_action,Matrix.smul_mulVec,left_smul]
#print axioms surface_det
#print axioms κ_unscaled
#print axioms surface_κ_action
end AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY
