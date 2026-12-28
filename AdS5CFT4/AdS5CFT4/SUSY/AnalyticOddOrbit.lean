import AdS5CFT4.SUSY.SuperBlocks
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! N=4 analytic superspace odd Ward orbit: Eden–Howe–West
hep-th/9905085 eqs.(1)–(6). X is the actual (2|2)×(2|2)
coordinate supermatrix, with independent bosonic 2×2 x,y and
odd blocks λ,π. The infinitesimal fractional action is
δX=B+A X+X D+X C X. At the bosonic locus the upper and
lower odd variations are independent linear maps in the
actual four odd parameter blocks. No four-point function is
assumed reconstructed by its bottom component here. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.AnalyticWard

abbrev M2(R:Type*):=Matrix (Fin 2) (Fin 2) R
abbrev Cell:=Fin 2⊕Fin 2
abbrev MCell(R:Type*):=Matrix Cell Cell R
abbrev Ix:=Fin 4×Fin 2×Fin 2
abbrev Points(R:Type*):=Fin 4→M2 R
abbrev Params(R:Type*):=Ix→R

def bosonic {R:Type*}[Zero R](x y:M2 R):MCell R:=fromBlocks x 0 0 y
def odd {R:Type*}[Zero R](a b:M2 R):MCell R:=fromBlocks 0 a b 0
def delta {R:Type*}[Ring R](X A B C D:MCell R):MCell R:=B+A*X+X*D+X*C*X
theorem actual_delta_at_body {R:Type*}[Ring R](x y a b c d α β γ δ:M2 R):
 delta (bosonic x y) (odd a α) (odd b β) (odd c γ) (odd d δ)=
 odd (b+a*y+x*d+x*c*y) (β+α*x+y*δ+y*γ*x):=by
 simp [delta,bosonic,odd,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add]

def asMat {R:Type*}(U:Params R)(k:Fin 4):M2 R:=fun a b=>U (k,a,b)
def response {R:Type*}[Ring R](x y:Points R)(U:Params R)(i:Fin 4):M2 R:=
 asMat U 0+asMat U 1*y i+x i*asMat U 2+x i*asMat U 3*y i

def orbitLin {R:Type*}[CommRing R](x y:Points R):Params R→ₗ[R]Params R where
 toFun U:=fun p=>response x y U p.1 p.2.1 p.2.2
 map_add':=by
  intro U V
  funext ⟨i,a,b⟩
  have H:∀k:Fin 4,asMat (U+V) k=asMat U k+asMat V k:=fun k=>rfl
  change response x y (U+V) i a b=response x y U i a b+response x y V i a b
  unfold response
  simp only [H,add_mul,mul_add,Matrix.add_apply]
  abel
 map_smul':=by
  intro c U
  funext ⟨i,a,b⟩
  have H:∀k:Fin 4,asMat (c • U) k=c • asMat U k:=fun k=>rfl
  change response x y (c • U) i a b=c*response x y U i a b
  unfold response
  simp only [H,smul_mul_assoc,mul_smul_comm,←smul_add,Matrix.smul_apply,smul_eq_mul]

def orbitMatrix {R:Type*}[CommRing R](x y:Points R):Matrix Ix Ix R:=
 fun p q=>orbitLin x y (Pi.single q 1) p
lemma unit_sum {R:Type*}[CommRing R](U:Params R):∑q:Ix,U q • Pi.single q (1:R)=U:=by
 classical
 funext p
 rw [Finset.sum_apply]
 simp [Pi.single_apply,smul_eq_mul,mul_ite]
theorem orbit_matrix_actual {R:Type*}[CommRing R](x y:Points R)(U:Params R):
 orbitMatrix x y*ᵥ U=orbitLin x y U:=by
 conv_rhs=>rw [←unit_sum U,map_sum]
 funext p
 simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,orbitMatrix,mul_comm]

/-- The rank witness uses four genuinely separated external and
internal points: scalar x=0,1,2,3 and y=x². Each independent
2×2 matrix entry is the same four-node interpolation problem. -/
def sampleX:Points ℂ:=fun i=>(i.val:ℂ) • (1:M2 ℂ)
def sampleY:Points ℂ:=fun i=>(i.val:ℂ)^2 • (1:M2 ℂ)
lemma sample_response(U:Params ℂ)(i:Fin 4):
 response sampleX sampleY U i=
 asMat U 0+(i.val:ℂ)^2 • asMat U 1+(i.val:ℂ) • asMat U 2+(i.val:ℂ)^3 • asMat U 3:=by
 unfold response sampleX sampleY
 simp only [mul_smul_comm,smul_mul_assoc,Matrix.mul_one,Matrix.one_mul,smul_smul]
 congr 1
lemma scalar_interpolation(a b c d:ℂ)
 (H0:a+0^2*b+0*c+0^3*d=0)
 (H1:a+1^2*b+1*c+1^3*d=0)
 (H2:a+2^2*b+2*c+2^3*d=0)
 (H3:a+3^2*b+3*c+3^3*d=0):a=0∧b=0∧c=0∧d=0:=by
 norm_num at H0 H1 H2 H3
 refine ⟨H0,?_,?_,?_⟩
 · linear_combination H0-(5/2:ℂ)*H1+2*H2-(1/2:ℂ)*H3
 · linear_combination 3*H1-(3/2:ℂ)*H2+(1/3:ℂ)*H3-(11/6:ℂ)*H0
 · linear_combination (1/2:ℂ)*H1-(1/2:ℂ)*H2+(1/6:ℂ)*H3-(1/6:ℂ)*H0
lemma sample_det_nonzero: (orbitMatrix sampleX sampleY).det≠0:=by
 have hinj:Function.Injective (orbitLin sampleX sampleY):=by
  intro U V H
  have E:orbitLin sampleX sampleY (U-V)=0:=by rw [map_sub,H,sub_self]
  apply sub_eq_zero.mp
  funext ⟨k,a,b⟩
  have H0:=congrFun E (0,a,b)
  have H1:=congrFun E (1,a,b)
  have H2:=congrFun E (2,a,b)
  have H3:=congrFun E (3,a,b)
  change response sampleX sampleY (U-V) 0 a b=0 at H0
  change response sampleX sampleY (U-V) 1 a b=0 at H1
  change response sampleX sampleY (U-V) 2 a b=0 at H2
  change response sampleX sampleY (U-V) 3 a b=0 at H3
  simp only [sample_response,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,asMat] at H0 H1 H2 H3
  have T:=scalar_interpolation ((U-V) (0,a,b)) ((U-V) (1,a,b)) ((U-V) (2,a,b)) ((U-V) (3,a,b))
    H0 H1 H2 H3
  fin_cases k
  · exact T.1
  · exact T.2.1
  · exact T.2.2.1
  · exact T.2.2.2
 have M:Function.Injective (fun U:Params ℂ=>orbitMatrix sampleX sampleY*ᵥ U):=by
  intro U V h
  change orbitMatrix sampleX sampleY*ᵥ U=orbitMatrix sampleX sampleY*ᵥ V at h
  rw [orbit_matrix_actual,orbit_matrix_actual] at h
  exact hinj h
 exact ((orbitMatrix sampleX sampleY).isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp M)).ne_zero

theorem orbit_surjective {R:Type*}[Field R](x y:Points R)(h:(orbitMatrix x y).det≠0):
 Function.Surjective (orbitLin x y):=by
 have H:=Matrix.mulVec_surjective_iff_isUnit.mpr ((orbitMatrix x y).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h))
 intro U
 obtain ⟨V,E⟩:=H U
 rw [orbit_matrix_actual] at E
 exact ⟨V,E⟩
#print axioms actual_delta_at_body
#print axioms orbit_matrix_actual
#print axioms sample_det_nonzero
#print axioms orbit_surjective
end AdS5CFT4.SUSY.AnalyticWard
