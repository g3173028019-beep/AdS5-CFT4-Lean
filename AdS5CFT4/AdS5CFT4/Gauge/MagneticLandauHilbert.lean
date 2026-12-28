import AdS5CFT4.Gauge.MagneticLandauMultiplicity
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # True torus transverse wavefunctions and kernel rank
The transverse circle has its geometric period Y, not a discrete lattice.
Its normalized Haar Fourier transform is unitary. Dirac and translation
conditions on rows impose separate linear conditions on the true continuum
wavefunctions; the finite rank below is for that solution space itself. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticLandau
open Complex Real MeasureTheory
open scoped ENNReal Topology
local instance (d:Box):Fact (0<d.Y):=⟨d.y_pos⟩
abbrev Slice (d:Box):=Lp ℂ 2 (@AddCircle.haarAddCircle d.Y _)
abbrev Field (d:Box):=ℝ→Slice d
def coeff (d:Box) (F:Field d):Row:=fun k x=>AddCircle.fourierCoeff (F x) k
def sequence (d:Box) (c:ZMod (M d)→ℂ) (x:ℝ):lp (fun _:ℤ=>ℂ) 2:=
  ⟨fun k=>wave d c k x,memℓp_gen (by simpa using (wave_sum d c x).2)⟩
def realize (d:Box) (c:ZMod (M d)→ℂ):Field d:=fun x=>
  (@AddCircle.fourierBasis d.Y _).repr.symm (sequence d c x)
theorem coeff_realize (d:Box) (c:ZMod (M d)→ℂ):coeff d (realize d c)=wave d c:=by
  funext k x;unfold coeff realize;rw [←AddCircle.fourierBasis_repr,LinearIsometryEquiv.apply_symm_apply];rfl
theorem coeff_injective (d:Box):Function.Injective (coeff d):=by
  intro F G h;funext x;apply (@AddCircle.fourierBasis d.Y _).repr.injective
  ext k;rw [AddCircle.fourierBasis_repr,AddCircle.fourierBasis_repr];exact congrFun (congrFun h k) x
theorem realize_injective (d:Box):Function.Injective (realize d):=by
  intro c c' h;have q:=congrArg (coeff d) h;rw [coeff_realize,coeff_realize] at q
  funext i;have e:=congrFun (congrFun q (i.val:ℤ)) (center d (i.val:ℤ));simpa [wave,gcenter,ZMod.natCast_zmod_val] using e
def embed (d:Box):(ZMod (M d)→ℂ)→ₗ[ℂ]Field d where
  toFun:=realize d
  map_add' x y:=by
    funext t;apply (@AddCircle.fourierBasis d.Y _).repr.injective;ext k
    change (@AddCircle.fourierBasis d.Y _).repr ((@AddCircle.fourierBasis d.Y _).repr.symm (sequence d (x+y) t)) k=(@AddCircle.fourierBasis d.Y _).repr ((realize d x t)+(realize d y t)) k
    simp only [map_add,LinearIsometryEquiv.apply_symm_apply,realize];change wave d (x+y) k t = wave d x k t+wave d y k t;simp [wave,add_mul]
  map_smul' a x:=by
    funext t;apply (@AddCircle.fourierBasis d.Y _).repr.injective;ext k
    change (@AddCircle.fourierBasis d.Y _).repr ((@AddCircle.fourierBasis d.Y _).repr.symm (sequence d (a•x) t)) k=(@AddCircle.fourierBasis d.Y _).repr (a•(realize d x t)) k
    simp only [map_smul,realize,LinearIsometryEquiv.apply_symm_apply];change wave d (a•x) k t = a * wave d x k t;simp [wave,mul_assoc]
def zeroModes (d:Box):Submodule ℂ (Field d):=LinearMap.range (embed d)
theorem actual_kernel (d:Box) (F:Field d):
    F∈zeroModes d ↔ solves d 1 (coeff d F) ∧ glued d (coeff d F):=by
  constructor
  · rintro ⟨c,rfl⟩;change solves d 1 (coeff d (realize d c)) ∧ glued d (coeff d (realize d c))
    rw [coeff_realize];exact ⟨(wave_solves d c).1,(wave_solves d c).2.1⟩
  · rintro ⟨s,g⟩
    have h:normal (coeff d F):=by
      have a:=((@AddCircle.fourierBasis d.Y _).repr (F 0)).memℓp.summable (by norm_num)
      simpa [normal,coeff,AddCircle.fourierBasis_repr] using a
    obtain ⟨c,e,_⟩:=(complete d _).mp ⟨s,g,h⟩
    exact ⟨c,coeff_injective d (by change coeff d (realize d c)=_;rw [coeff_realize,e])⟩
theorem rank_zeroModes (d:Box):Module.finrank ℂ (zeroModes d)=M d:=by
  have e:=LinearEquiv.ofInjective (embed d) (realize_injective d)
  change Module.finrank ℂ (LinearMap.range (embed d))=M d;rw [←e.finrank_eq];simp
#print axioms actual_kernel
#print axioms rank_zeroModes
end AdS5CFT4.Gauge.MagneticLandau
