import AdS5CFT4.SUSY.BPSRoots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-! # Radial real structure, and compact energy as the cylinder time generator
The radial partner's sign is the compact twistor metric, not a manual choice
of eight favorable squares. The compact energy is one half of P_time+K_time
in the same null basis used to act on the AdS boundary. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.BPS
open scoped Matrix

def halfScale : ℂ := (Real.sqrt 2 : ℝ)/2
def unitFrame : TMat := halfScale • changeBasis

private theorem scale_sq : halfScale*halfScale*(2:ℂ)=1 := by
  have hh : ((Real.sqrt 2 : ℝ):ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
  unfold halfScale; linear_combination hh/2

@[simp] theorem frame_star : unitFrameᴴ=unitFrame := by
  simp [unitFrame,halfScale,changeBasis,Matrix.conjTranspose_smul,Matrix.fromBlocks_conjTranspose,
    Complex.star_def]

@[simp] theorem frame_square : unitFrame*unitFrame=1 := by
  simp only [unitFrame,Matrix.smul_mul,Matrix.mul_smul,frame_invertible,smul_smul]
  rw [← mul_assoc,scale_sq,one_smul]

theorem frame_metric : unitFrame*H=compactH*unitFrame := by
  simp [unitFrame,Matrix.smul_mul,Matrix.mul_smul,frame_intertwines]

theorem metric_frame : H*unitFrame=unitFrame*compactH := by
  have h:=congrArg Matrix.conjTranspose frame_metric
  simpa [Matrix.conjTranspose_mul,compactH,Matrix.fromBlocks_conjTranspose] using h

def compactOdd (B : SpinFlavor) : SMat := Matrix.fromBlocks 0 B (Complex.I • (Bᴴ*compactH)) 0

theorem real_odd_compact (B : SpinFlavor) :
    evenM unitFrame 1 * oddM B * evenM unitFrame 1 = compactOdd (unitFrame*B) := by
  simp [evenM,oddM,compactOdd,Matrix.fromBlocks_multiply,Matrix.smul_mul,
    Matrix.conjTranspose_mul,Matrix.mul_assoc,metric_frame]

def tInd (a : Roots) : T4 := if a.1=0 then .inl a.2.1 else .inr a.2.1
def fInd (a : Roots) : F4 := if a.1=0 then Fin.natAdd 2 a.2.2 else Fin.castAdd 2 a.2.2
def slot (a : Roots) : SpinFlavor := Matrix.single (tInd a) (fInd a) 1

private theorem ts_as (a : Roots) : ts a=.inl (tInd a) := by
  by_cases h:a.1=0 <;> simp [ts,tInd,h,tP,tM]
private theorem fs_as (a : Roots) : fs a=.inr (fInd a) := by
  by_cases h:a.1=0 <;> simp [fs,fInd,h,fP,fM]

private def polarity : T4→ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
private theorem compact_diag : compactH=Matrix.diagonal polarity := by
  ext (i|i) (j|j) <;> simp [compactH,polarity,Matrix.one_apply,Matrix.diagonal_apply,Sum.elim]
  split <;> simp_all

private theorem polar_slot (a : Roots) : polarity (tInd a)=sg a := by
  by_cases h:a.1=0 <;> simp [polarity,tInd,sg,h,Sum.elim]

private theorem lower_slot (a : Roots) :
    (slot a)ᴴ*compactH=sg a • Matrix.single (fInd a) (tInd a) (1:ℂ) := by
  ext i j
  rw [slot,Matrix.conjTranspose_single,compact_diag,Matrix.mul_diagonal]
  by_cases hh : fInd a=i <;> by_cases jj : tInd a=j <;> subst_vars <;>
    simp_all [Matrix.single,polar_slot,smul_eq_mul]

/-- The root partner used in the unitary positivity theorem is exactly the
one prescribed by the real compact form of our earlier 8×8 supermatrices. -/
theorem compact_root_real (a : Roots) : compactOdd (slot a)=raising a+Complex.I • partner a := by
  rw [compactOdd,lower_slot,partner,raising,ts_as,fs_as,slot]
  ext (i|i) (j|j) <;> simp [Matrix.single,smul_eq_mul]

theorem energy_is_compact : energy=evenM ((1/2:ℂ) • compactH) 0 := by
  ext a b
  rcases a with (a|a)|a <;> rcases b with (b|b)|b <;>
    fin_cases a <;> fin_cases b <;>
    norm_num [energy,diagEntry,tP,tM,Fin.sum_univ_two,evenM,compactH,Matrix.single,Matrix.one_apply]

/-- The anti-Hermitian compact-time generator in the null frame equals
one half the sum of the already implemented real time translation and K. -/
theorem time_generator :
    unitFrame*(Complex.I • ((1/2:ℂ) • compactH))*unitFrame =
      (1/2:ℂ) • (pTw 1+kTw 1) := by
  simp only [Matrix.mul_smul,Matrix.smul_mul,← metric_frame,Matrix.mul_assoc,frame_square,Matrix.mul_one]
  rw [smul_comm]
  congr 1
  simp [H,pTw,kTw,Matrix.fromBlocks_smul,Matrix.fromBlocks_add]

#print axioms real_odd_compact
#print axioms compact_root_real
#print axioms time_generator
end AdS5CFT4.SUSY.Super.BPS
