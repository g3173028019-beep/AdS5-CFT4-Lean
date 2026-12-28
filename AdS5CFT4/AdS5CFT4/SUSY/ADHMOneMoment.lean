import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic
/-! Ordinary charge-one framed ADHM data for N=4 U(N) SYM /
D(-1)-D3. The source D/F-flat moment equations in the
Dorey–Hollowood–Khoze–Mattis review hep-th/0206063 §II.4
are physical input; their literal k=1 matrix contractions
and actual gauge scaling are checked. Positive real FI
is the usual resolution/regulator (or noncommutative
deformation), not assumed in the undeformed SYM sector.
-/
noncomputable section
open scoped Matrix
namespace AdS5CFT4.SUSY.ADHMOne
structure Data(N:ℕ) where
 B1:ℂ
 B2:ℂ
 I:Fin N→ℂ
 J:Fin N→ℂ
variable {N:ℕ}
def bmat(z:ℂ):Matrix (Fin 1) (Fin 1) ℂ:=fun _ _=>z
def row(v:Fin N→ℂ):Matrix (Fin 1) (Fin N) ℂ:=fun _ j=>v j
def col(v:Fin N→ℂ):Matrix (Fin N) (Fin 1) ℂ:=fun i _=>v i
def bracket{n:ℕ}(A B:Matrix (Fin n) (Fin n) ℂ):Matrix (Fin n) (Fin n) ℂ:=A*B-B*A
def muCmat(d:Data N):Matrix (Fin 1) (Fin 1) ℂ:=
 bracket (bmat d.B1) (bmat d.B2)+row d.I*col d.J
def muRmat(d:Data N):Matrix (Fin 1) (Fin 1) ℂ:=
 bracket (bmat d.B1) (bmat d.B1)ᴴ+bracket (bmat d.B2) (bmat d.B2)ᴴ+
 row d.I*(row d.I)ᴴ-(col d.J)ᴴ*col d.J
def pairing(I J:Fin N→ℂ):ℂ:=∑k,I k*J k
def length2(v:Fin N→ℂ):ℝ:=∑k,Complex.normSq (v k)
def muR(d:Data N):ℝ:=length2 d.I-length2 d.J
theorem actual_muC(d:Data N):muCmat d 0 0=pairing d.I d.J:=by
 simp [muCmat,bracket,bmat,row,col,pairing,Matrix.mul_apply,Fin.sum_univ_one,mul_comm d.B1 d.B2]
lemma mul_conj(z:ℂ):z*star z=(Complex.normSq z:ℂ):=by
 rw [Complex.star_def,Complex.mul_conj]
theorem actual_muR(d:Data N):muRmat d 0 0=(muR d:ℂ):=by
 have Z(z:ℂ):bracket (bmat z) (bmat z)ᴴ=0:=by
  apply Matrix.ext;intro i j
  fin_cases i;fin_cases j
  simp [bracket,bmat,Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm]
 rw [muRmat,Z,Z,zero_add,zero_add]
 simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,row,col]
 have I:∑k:Fin N,d.I k*star (d.I k)=(length2 d.I:ℂ):=by
  unfold length2;rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl;intro k _;exact mul_conj _
 have J:∑k:Fin N,star (d.J k)*d.J k=(length2 d.J:ℂ):=by
  simp_rw [mul_comm (star (d.J _)),mul_conj]
  simp [length2,←Complex.ofReal_sum]
 rw [I,J,muR,Complex.ofReal_sub]
def stable(d:Data N):Prop:=d.I≠0
def cLevel(d:Data N):Prop:=pairing d.I d.J=0
def rLevel(ζ:ℝ)(d:Data N):Prop:=muR d=ζ
def scale(g:ℂ)(d:Data N):Data N:={d with I:=fun k=>g*d.I k,J:=fun k=>g⁻¹*d.J k}
theorem actual_scale_comp(g h:ℂ)(d:Data N):scale g (scale h d)=scale (g*h) d:=by
 cases d
 simp [scale,mul_assoc]
 funext k;ring
theorem actual_scale_one(d:Data N):scale 1 d=d:=by cases d;simp [scale]
theorem pairing_scale(g:ℂ)(hg:g≠0)(d:Data N):pairing (scale g d).I (scale g d).J=pairing d.I d.J:=by
 unfold pairing scale
 apply Finset.sum_congr rfl
 intro i _
 field_simp [hg] <;>ring
lemma length2_nonneg(v:Fin N→ℂ):0≤length2 v:=Finset.sum_nonneg fun i _=>Complex.normSq_nonneg _
lemma length2_faithful(v:Fin N→ℂ):length2 v=0↔v=0:=by
 constructor
 · intro h;funext i
   exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _=>Complex.normSq_nonneg _).mp h i (Finset.mem_univ i))
 · rintro rfl;simp [length2]
lemma stable_pos(d:Data N)(h:stable d):0<length2 d.I:=
 lt_of_le_of_ne (length2_nonneg _) (fun E=>h ((length2_faithful _).mp E.symm))
theorem scale_lengths(g:ℂ)(d:Data N):
 length2 (scale g d).I=Complex.normSq g*length2 d.I ∧
 length2 (scale g d).J=(Complex.normSq g)⁻¹*length2 d.J:=by
 constructor <;>simp [length2,scale,map_mul,Complex.normSq_mul,Complex.normSq_inv,Finset.mul_sum]
theorem actual_scale_real(g:ℂ)(d:Data N):
 muR (scale g d)=Complex.normSq g*length2 d.I-(Complex.normSq g)⁻¹*length2 d.J:=by
 rw [muR,(scale_lengths g d).1,(scale_lengths g d).2]
theorem stable_level{ζ:ℝ}(hζ:0<ζ)(d:Data N)(h:rLevel ζ d):stable d:=by
 intro h0
 have E:length2 d.I=0:=(length2_faithful _).2 h0
 unfold rLevel muR at h
 have F:=length2_nonneg d.J
 linarith
#print axioms actual_muC
#print axioms actual_muR
#print axioms pairing_scale
#print axioms actual_scale_real
#print axioms stable_level
end AdS5CFT4.SUSY.ADHMOne
