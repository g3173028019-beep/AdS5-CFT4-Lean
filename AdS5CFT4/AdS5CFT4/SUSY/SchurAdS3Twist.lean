import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
/-! Actual AdS5 vector-localization intertwiner, Bonetti--Rastelli
arXiv:1612.06514 (3.58)--(3.60), at the fixed polar locus.
Use independent complexified scalar values (φ8,φ9,φ0). The fixed
AdS3 plane and the boundary holomorphic hierarchy are checked in
actual coordinates; the parent BPS equations are the paper's input. -/
noncomputable section
namespace AdS5CFT4.SUSY.SchurBulk
open Real Complex Filter
open scoped Topology
@[ext] structure Scalars where
 u:ℂ
 v:ℂ
 h:ℂ
@[ext] structure OneForm where
 hol:ℂ
 anti:ℂ
 rad:ℂ
def twist(R z w:ℂ)(x:Scalars):OneForm:=
 ⟨-Complex.I*R^2/(2*z^2)*((x.u+Complex.I*x.v)+2*Complex.I*w/R*x.h-w^2/R^2*(x.u-Complex.I*x.v)),
  -Complex.I/2*(x.u-Complex.I*x.v),R/z*(x.h+Complex.I*w/R*(x.u-Complex.I*x.v))⟩
def untwist(R z w:ℂ)(p:OneForm):Scalars:=
 let a:=2*Complex.I*p.anti
 let h:=z/R*p.rad-Complex.I*w/R*a
 let b:=2*Complex.I*z^2/R^2*p.hol-2*Complex.I*w/R*h+w^2/R^2*a
 ⟨(a+b)/2,(b-a)/(2*Complex.I),h⟩
theorem left_inverse {R z w:ℂ}(HR:R≠0)(HZ:z≠0)(x:Scalars):
 untwist R z w (twist R z w x)=x:=by
 have HI:Complex.I≠0:=Complex.I_ne_zero
 have I2:=Complex.I_sq
 have I3:Complex.I^3= -Complex.I:=by rw [pow_succ,Complex.I_sq];ring
 have I4:Complex.I^4=1:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq];norm_num
 have I5:Complex.I^5=Complex.I:=by rw [pow_succ,I4,one_mul]
 apply Scalars.ext <;>simp [twist,untwist]
 all_goals
   field_simp [HR,HZ,HI] <;> ring_nf <;>
     simp only [I2,I3,I4,I5] <;> ring
theorem right_inverse {R z w:ℂ}(HR:R≠0)(HZ:z≠0)(p:OneForm):
 twist R z w (untwist R z w p)=p:=by
 have HI:Complex.I≠0:=Complex.I_ne_zero
 apply OneForm.ext <;>simp [twist,untwist]
 all_goals
   field_simp [HR,HZ,HI] <;>ring_nf <;>
     simp only [pow_succ,Complex.I_sq,Complex.I_mul_I] <;>ring
def regularized(R:ℂ)(z:ℝ)(w:ℂ)(x:Scalars):OneForm:=
 ⟨-Complex.I*R^2/2*((x.u+Complex.I*x.v)+2*Complex.I*w/R*x.h-w^2/R^2*(x.u-Complex.I*x.v)),
  -Complex.I/2*(z:ℂ)^2*(x.u-Complex.I*x.v),R*(z:ℂ)*(x.h+Complex.I*w/R*(x.u-Complex.I*x.v))⟩
def scaled(z:ℝ)(x:Scalars):Scalars:=⟨(z:ℂ)^2*x.u,(z:ℂ)^2*x.v,(z:ℂ)^2*x.h⟩
theorem actual_regularized(R w:ℂ){z:ℝ}(Z:z≠0)(x:Scalars):
 twist R z w (scaled z x)=regularized R z w x:=by
 have H:(z:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Z
 apply OneForm.ext <;>simp [twist,regularized,scaled] <;>field_simp [H] <;>ring
theorem chiral_boundary (R w:ℂ)(u v h:ℝ→ℂ)(U:ContinuousAt u 0)(V:ContinuousAt v 0)(H:ContinuousAt h 0):
 Tendsto (fun z:ℝ=>(twist R z w (scaled z ⟨u z,v z,h z⟩)).hol) (𝓝[>] 0)
  (𝓝 (regularized R 0 w ⟨u 0,v 0,h 0⟩).hol) ∧
 Tendsto (fun z:ℝ=>(twist R z w (scaled z ⟨u z,v z,h z⟩)).anti) (𝓝[>] 0) (𝓝 0) ∧
 Tendsto (fun z:ℝ=>(twist R z w (scaled z ⟨u z,v z,h z⟩)).rad) (𝓝[>] 0) (𝓝 0):=by
 have Ch:ContinuousAt (fun z:ℝ=>(regularized R z w ⟨u z,v z,h z⟩).hol) 0:=by
   simp [regularized];fun_prop (disch:=assumption)
 have Ca:ContinuousAt (fun z:ℝ=>(regularized R z w ⟨u z,v z,h z⟩).anti) 0:=by
   simp [regularized];fun_prop (disch:=assumption)
 have Cr:ContinuousAt (fun z:ℝ=>(regularized R z w ⟨u z,v z,h z⟩).rad) 0:=by
   simp [regularized];fun_prop (disch:=assumption)
 refine ⟨?_,?_,?_⟩
 · apply (Ch.tendsto.mono_left nhdsWithin_le_nhds).congr'
   filter_upwards [self_mem_nhdsWithin] with z hz
   rw [actual_regularized R w (ne_of_gt hz)]
 · have T:Tendsto (fun z:ℝ=>(regularized R z w ⟨u z,v z,h z⟩).anti) (𝓝[>] 0) (𝓝 0):=by
     simpa [regularized] using Ca.tendsto.mono_left nhdsWithin_le_nhds
   apply T.congr';filter_upwards [self_mem_nhdsWithin] with z hz
   rw [actual_regularized R w (ne_of_gt hz)]
 · have T:Tendsto (fun z:ℝ=>(regularized R z w ⟨u z,v z,h z⟩).rad) (𝓝[>] 0) (𝓝 0):=by
     simpa [regularized] using Cr.tendsto.mono_left nhdsWithin_le_nhds
   apply T.congr';filter_upwards [self_mem_nhdsWithin] with z hz
   rw [actual_regularized R w (ne_of_gt hz)]
def polarGram(R z ρ:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=Matrix.diagonal ![R^2/z^2,R^2/z^2,R^2/z^2,R^2*ρ^2/z^2,R^2/z^2]
theorem actual_volume{R z ρ:ℝ}(HR:0<R)(HZ:0<z)(HP:0≤ρ):
 sqrt (polarGram R z ρ).det=R^5*ρ/z^5:=by
 have D:(polarGram R z ρ).det=(R^5*ρ/z^5)^2:=by
  unfold polarGram;rw [Matrix.det_diagonal];simp [Fin.prod_univ_succ];ring
 rw [D,Real.sqrt_sq (show 0≤R^5*ρ/z^5 by positivity)]
theorem actual_fixed_locus(x y:ℝ):(-y)^2+x^2=0 ↔ x=0 ∧ y=0:=by
 constructor
 · intro H;constructor <;>nlinarith [sq_nonneg x,sq_nonneg y]
 · rintro ⟨rfl,rfl⟩;norm_num
#print axioms left_inverse
#print axioms chiral_boundary
#print axioms actual_fixed_locus
end AdS5CFT4.SUSY.SchurBulk
