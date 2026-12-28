import AdS5CFT4.SUSY.SchurIIBTensorSpinor
import AdS5CFT4.SUSY.SchurS5Opposite
/-! The literal nonzero round-sphere spinor harmonic jets in the
oriented north-pole orthonormal coframe. Their 4-component internal
Dirac eigenvalues follow from the globally defined extrinsic
harmonics, not from the IIB mass table. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin
open SphereSpin
def upperV(v:Spin6→ℂ):V4:=fun i=>v (Sum.inl i)
lemma north_zero:tangent north 0=0:=by
 ext i;simp [north,tangent,axis]
lemma north_axis(i:Fin 5):tangent north i.succ=axis i.succ:=by
 ext j;simp [north,tangent,axis,Fin.succ_ne_zero i]
lemma slash_zero:slash (0:Vec)=0:=by simp [slash]
lemma north_tangent_mul(i:Fin 5)(v:Spin6→ℂ):
 upperV (c north (axis i.succ) *ᵥ v)=upper (c north (axis i.succ)) *ᵥ upperV v:=by
 simp only [north,c,slash_axis]
 rw [show (0:Fin 6)=(0:Fin 5).castSucc from rfl,gamma_cast]
 refine Fin.lastCases ?_ (fun j=>?_) i
 · rw [show (Fin.last 4).succ=Fin.last 5 from rfl,gamma_last]
   ext a
   simp [upperV,upper,lift,sixth,Matrix.fromBlocks_multiply,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
 · rw [show j.castSucc.succ=j.succ.castSucc from rfl,gamma_cast]
   ext a
   simp [upperV,upper,lift,Matrix.fromBlocks_multiply,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
lemma τ_apply(i:Fin 5)(v:Spin6→ℂ):
 τ i *ᵥ upperV v=Complex.I • upperV (c north (axis i.succ) *ᵥ v):=by
 rw [τ_north,north_tangent_mul]
 have E:upper (Complex.I • c north (axis i.succ))=Complex.I • upper (c north (axis i.succ)):=rfl
 rw [E,Matrix.smul_mulVec]
def cjet(m:Spin6→ℂ)(df:Vec→Spin6→ℂ)(v:Vec):Spin6→ℂ:=df v+Ω north v *ᵥ m
def sjet(m:Spin6→ℂ)(df:Vec→Spin6→ℂ)(i:Fin 5):V4:=upperV (cjet m df (axis i.succ))
lemma upper_sum{ι:Type*}(s:Finset ι)(f:ι→Spin6→ℂ):
 upperV (∑i∈s,f i)=∑i∈s,upperV (f i):=by ext j;simp [upperV,Finset.sum_apply]
theorem from_sphere_jet(m:Spin6→ℂ)(df:Vec→Spin6→ℂ):
 dS (sjet m df)=Complex.I • upperV (∑i,c north (tangent north i) *ᵥ cjet m df (tangent north i)):=by
 unfold dS sjet
 simp_rw [τ_apply]
 rw [←Finset.smul_sum,←upper_sum]
 have H:(∑i:Fin 6,c north (tangent north i) *ᵥ cjet m df (tangent north i))=
    ∑i:Fin 5,c north (axis i.succ) *ᵥ cjet m df (axis i.succ):=by
  rw [Fin.sum_univ_succ,north_zero]
  have C:c north 0=0:=by rw [c,slash_zero,mul_zero]
  rw [C,Matrix.zero_mulVec,zero_add]
  simp_rw [north_axis]
 rw [H]
def heavyU(k:ℕ):V4:=upperV (spinor k north)
def lightU(k:ℕ):V4:=upperV (posMode k north)
def heavyS(k:ℕ):Fin 5→V4:=sjet (spinor k north) (dspin k north)
def lightS(k:ℕ):Fin 5→V4:=sjet (posMode k north) (dposMode k north)
theorem heavy_eigen(k:ℕ):dS (heavyS k)=(-Complex.I*((k:ℂ)+5/2)) • heavyU k:=by
 rw [heavyS,from_sphere_jet]
 change Complex.I • upperV (sphereDirac k north)=_
 rw [negative_branch k north unit_test]
 ext i
 simp [heavyU,upperV];ring
theorem light_eigen(k:ℕ):dS (lightS k)=(Complex.I*((k:ℂ)+5/2)) • lightU k:=by
 rw [lightS,from_sphere_jet]
 change Complex.I • upperV (diracPos k north)=_
 rw [positive_branch k north unit_test]
 ext i
 simp [lightU,upperV];ring
lemma heavy_nonzero(k:ℕ):heavyU k≠0:=by
 intro H
 have E:=congrFun H (Sum.inl 0)
 rw [heavyU,north,nonzero_at_unit] at E
 norm_num [upperV,v0,v4] at E
lemma light_nonzero(k:ℕ):lightU k≠0:=by
 intro H
 have E:=congrFun H (Sum.inl 0)
 have P:mode w0 k north=w0:=by rw [mode,Z,polarized_phase,north];simp [axis]
 rw [lightU,posMode,P,north,slash_axis,show (0:Fin 6)=(0:Fin 5).castSucc from rfl,gamma_cast] at E
 norm_num [upperV,w0,v4,lift,SchurKK.Γ,SchurKK.radial,
  Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply] at E
#print axioms from_sphere_jet
#print axioms heavy_eigen
#print axioms light_eigen
#print axioms heavy_nonzero
#print axioms light_nonzero
end AdS5CFT4.SUSY.IIBSpin
