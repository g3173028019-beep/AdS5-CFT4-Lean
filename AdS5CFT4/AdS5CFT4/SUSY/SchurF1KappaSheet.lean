import AdS5CFT4.SUSY.SchurF1KappaRadial
import AdS5CFT4.SUSY.SchurD3KappaHalf
/-! Actual half-BPS straight Lorentzian F1 worldsheet sector.
Use the previously solved packed ten-dimensional local KSE and
the physical normalized antilinear κ, not just a component count.
The string sits at the chosen regular sphere basepoint. -/
noncomputable section
open Matrix BigOperators Real
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin

def f1x(t:ℝ):Boundary:=t • eaxis 0
def f1Rplus(v:V16):V16:=(1/2:ℝ) • (v+aK rGamma *ᵥ v)
def f1Rminus(v:V16):V16:=(1/2:ℝ) • (v-aK rGamma *ᵥ v)
def f1Wave(v:V16)(t z:ℝ):V16:=
 (z^(1/2:ℝ):ℝ) • f1Rplus v+
 (z^(-1/2:ℝ):ℝ) • (f1Rminus v+t • (aK (gLower 0) *ᵥ f1Rplus v))

lemma aK_rows(A:M)(v:V16)(i j:SchurKK.Spin):
 (aK A *ᵥ v) (i,j)=(A *ᵥ seedRow v i) j:=by
 simp [aK,Matrix.mulVec,dotProduct,Matrix.kronecker_apply,Fintype.sum_prod_type,Matrix.one_apply,
  seedRow,ite_mul,Finset.sum_ite_eq,Finset.sum_ite_eq']
lemma f1plus_row(v:V16)(i:SchurKK.Spin):
 seedRow (f1Rplus v) i=pPlus (seedRow v i):=by
 ext j
 change (f1Rplus v) (i,j)=pPlus (seedRow v i) j
 simp [f1Rplus,pPlus,aK_rows,seedRow]
lemma f1minus_row(v:V16)(i:SchurKK.Spin):
 seedRow (f1Rminus v) i=pMinus (seedRow v i):=by
 ext j
 change (f1Rminus v) (i,j)=pMinus (seedRow v i) j
 simp [f1Rminus,pMinus,aK_rows,seedRow]
lemma f1_bx(t:ℝ)(a:V4):bx (f1x t) a=t • (gLower 0 *ᵥ a):=by
 unfold bx f1x eaxis
 simp [Pi.smul_apply,smul_eq_mul,mul_ite,ite_smul]
lemma actual_f1_wave(f:V16)(t z:ℝ):packed f (f1x t) z=left (f1Wave f t z):=by
 ext p
 rcases p with p|p
 · rcases p with ⟨i,j⟩
   rw [packed_entry]
   change seedWave (seedRow f i) (f1x t) z j=f1Wave f t z (i,j)
   unfold seedWave wave f1Wave
   rw [f1_bx]
   simp only [Pi.add_apply,Pi.smul_apply,aK_rows,f1plus_row]
   rw [←f1plus_row f i,←f1minus_row f i]
   rfl
 · rw [packed_right_zero]
   rfl

lemma Q_Rplus(v:V16):f1Q (f1Rplus v)=f1Rplus (f1Q v):=by
 rw [f1Rplus,f1Q_smul,f1Q_add,Q_radial,f1Rplus]
lemma Q_sub(u v:V16):f1Q (u-v)=f1Q u-f1Q v:=Qlinear.map_sub _ _
lemma Q_Rminus(v:V16):f1Q (f1Rminus v)=f1Rminus (f1Q v):=by
 rw [f1Rminus,f1Q_smul,Q_sub,Q_radial,f1Rminus]
theorem Q_sheet_wave(f:V16)(t z:ℝ):
 f1Q (f1Wave f t z)=f1Wave (f1Q f) t z:=by
 simp only [f1Wave,f1Q_smul,f1Q_add,Q_Rplus,Q_Rminus,Q_time]
lemma f1Wave_initial(v:V16):f1Wave v 0 1=v:=by
 unfold f1Wave
 simp only [Real.one_rpow,one_smul,zero_smul,add_zero]
 unfold f1Rplus f1Rminus;module
theorem f1_actual_projection_iff{L:ℝ}(hL:0<L)(f:V16):
 (∀t z:ℝ,0<z→f1κ L z (packed f (f1x t) z)=packed f (f1x t) z)
 ↔ f∈f1Fixed:=by
 constructor
 · intro h
   have E:=h 0 1 (by norm_num)
   rw [actual_f1_wave,f1Wave_initial] at E
   exact (local_F1_condition hL (by norm_num) f).mp E
 · intro h t z hz
   have H:f1Q f=f:=h
   rw [actual_f1_wave,f1_κ_positive hL hz,Q_sheet_wave,H]

/-- The actual solved KSE along this regular F1 sheet has a 16-real
parameter family of preserved seeds. The previous background
equations and this κ restriction are classical, not the full Wilson
line quantum field theory. -/
theorem f1_actual_preserved_dimension:Module.finrank ℝ f1Fixed=16:=F1_fixed_dim
#print axioms actual_f1_wave
#print axioms Q_sheet_wave
#print axioms f1_actual_projection_iff
#print axioms f1_actual_preserved_dimension
end AdS5CFT4.SUSY.IIBSpin
