import AdS5CFT4.Perturbative.SO6FlavourKernel
import AdS5CFT4.Perturbative.SO6RibbonSew
import AdS5CFT4.Perturbative.SO6ScalarBubble
/-! # Protected state fixes the flavor-blind term on actual color traces
A genuine traceless Hermitian color configuration witnesses that the
quadratic chiral observable is nonzero at every N≥2; no equality on a
formal flavor tensor is substituted for its gauge-invariant Ward identity.
The one-loop requirement that this protected two-site trace have no
anomalous dimension fixes the remaining scalar coefficient. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SO6
open Matrix AdS5CFT4.SUSY.Polarized AdS5CFT4.Protected.KK.S5
open AdS5CFT4.Protected.Witten Real MeasureTheory
open scoped BigOperators
set_option linter.unusedSimpArgs false
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def observable (T:State) (Y:F→Mat ι ℂ):=∑i:F,∑j:F,T i j*(Y i*Y j).trace
def H (a b:ι):Mat ι ℂ:=unit a a-unit b b
def probe (a b:ι) (f:F):Mat ι ℂ:=if f=0 then H a b else 0
theorem probe_real (a b:ι) (f:F):(probe a b f).IsHermitian ∧ (probe a b f).trace=0:=by
  unfold probe H unit;split
  · constructor
    · unfold Matrix.IsHermitian;rw [Matrix.conjTranspose_sub];simp
    · simp
  · simp
theorem Hsq {a b:ι} (D:a≠b):(H a b*H a b).trace=2:=by
  unfold H unit;rw [sub_mul,mul_sub,mul_sub,Matrix.single_mul_single_of_ne (1:ℂ) a a b D 1,
    Matrix.single_mul_single_of_ne (1:ℂ) b b a D.symm 1];simp;norm_num
theorem actual_probe {a b:ι} (D:a≠b) (T:State):observable T (probe a b)=2*T 0 0:=by
  unfold observable probe
  rw [Finset.sum_eq_single 0 (by intro i _ E;simp [E]) (by simp),
    Finset.sum_eq_single 0 (by intro i _ E;simp [E]) (by simp)]
  simp [Hsq D,mul_comm]
def swapped (T:State):State:=T.transpose
def circleRow (b:ℂ) (T:State):=completed b T+(completed b (swapped T)).transpose
def actualWard (b:ℂ) (ι:Type*) [Fintype ι] [DecidableEq ι]:Prop:=
    ∀Y:F→Mat ι ℂ,(∀ f,(Y f).IsHermitian ∧ (Y f).trace=0)→ observable (circleRow b (pure polar polar)) Y=0
theorem from_ward {a b:ι} (D:a≠b) {k:ℂ} (W:actualWard k ι):k=1:=by
  have U:=W (probe a b) (probe_real a b)
  rw [actual_probe D,circleRow,swapped,transpose_pure,on_highest] at U
  simp [Matrix.transpose_apply,pure,polar] at U
  exact sub_eq_zero.mp U

theorem all_links {a b:ι} (D:a≠b) {k:ℂ} (W:actualWard k ι) (T:State):completed k T=density T:=by
  apply fixed_by_primary;rw [from_ward D W,on_highest];simp
theorem tensor_singlet {a b:ι} (D:a≠b) {k:ℂ} (W:actualWard k ι):
    circleRow k (1:State)=(12:ℂ) • (1:State):=by
  unfold circleRow swapped;rw [transpose_one,all_links D W,singlet];ext i j
  simp [Matrix.one_apply,eq_comm];split <;>norm_num
theorem observable_scale (w:ℂ) (T:State) (Y:F→Mat ι ℂ):observable (w • T) Y=w*observable T Y:=by
  simp only [observable,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
theorem konishi (g:ℝ) {a b:ι} (D:a≠b) {k:ℂ} (Ward:actualWard k ι) (Y:F→Mat ι ℂ):
    ((g*Fintype.card ι/(16*π^2):ℝ):ℂ)*observable (circleRow k 1) Y=
    ((3*(g*Fintype.card ι)/(4*π^2):ℝ):ℂ)*observable 1 Y:=by
  rw [tensor_singlet D Ward,observable_scale];push_cast;ring
theorem integrated_quartic (N:ℕ) {g L:ℝ} (G:0<g) (l:0≤L) {a b:E4} (diff:b≠a) (u v w z:Source):
    Complex.ofReal ((N:ℝ)/(g/2)*(∫y:E4,bubble (g/2) L a b y))*
    (-(1/4:ℂ)*AdS5CFT4.Gauge.potentialSquare (fields ![u,v,z,w]))=
    ((2*L*(g*N/(16*π^2)):ℝ):ℂ)*read (potential (pure u v)) w z:=by
  rw [scalar_link_log N G l diff,actual_tensor]
end AdS5CFT4.Perturbative.SO6
#print axioms AdS5CFT4.Perturbative.SO6.integrated_quartic
#print axioms AdS5CFT4.Perturbative.SO6.konishi
