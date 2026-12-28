import AdS5CFT4.Gauge.BackgroundHeatTrace
import AdS5CFT4.Gauge.BackgroundColorTrace
/-! Selected pure-gauge-background one-loop parity-even divergence of 4d N=4
SYM in background Feynman gauge, with all six scalar and fermion backgrounds
zero. External input: local flat Seeley--DeWitt coefficient for a Laplace-type
operator −(∇²+E), namely [(1/12)tr Ω²+(1/2)tr E²] plus the local total
Laplacian of tr E (and the common (4π)^−2 factor), and the ordinary Gaussian/
FP/parity-even fermion determinant weights. The trace operations below are
actual finite matrices of the common adjoint representation, not labels for
postulated β-function coefficients. No interacting nonperturbative claim. -/
noncomputable section
namespace AdS5CFT4.Gauge.Background
open Matrix AdS5CFT4.SUSY.SchurKK
open scoped Kronecker
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def scalarHeat(Ω:V→V→CMat ι):ℂ:=curvNorm Ω/12
def vectorHeat(Ω:V→V→CMat ι):ℂ:=field2 (σ:=V) Ω/12+trace (ev Ω*ev Ω)/2
def spinHeat(Ω:V→V→CMat ι):ℂ:=field2 (σ:=Spin) Ω/12+trace (es Ω*es Ω)/2
/-- One real gauge vector, one complex FP ghost, six real scalars, and four
single Weyl fermions (each parity-even quarter of the Dirac squared logdet). -/
def fullHeat(Ω:V→V→CMat ι):ℂ:=vectorHeat Ω/2-scalarHeat Ω+6*scalarHeat Ω/2-4*spinHeat Ω/4

theorem genuine_spin_weights(Ω:V→V→CMat ι)(H:∀i j,Ω j i= -Ω i j):
    vectorHeat Ω= -(5/3)*curvNorm Ω ∧ spinHeat Ω= -(2/3)*curvNorm Ω:=by
  constructor
  · rw [vectorHeat,connection_trace,vector_trace Ω H];norm_num <;>ring
  · rw [spinHeat,connection_trace,spin_trace Ω H];norm_num <;>ring

theorem full_cancellation(Ω:V→V→CMat ι)(H:∀i j,Ω j i= -Ω i j):fullHeat Ω=0:=by
  obtain ⟨V,S⟩:=genuine_spin_weights Ω H
  rw [fullHeat,V,S,scalarHeat];ring

theorem general_field_content(Ω:V→V→CMat ι)(H:∀i j,Ω j i= -Ω i j)(ns nf:ℕ):
    vectorHeat Ω/2-scalarHeat Ω+(ns:ℂ)*scalarHeat Ω/2-(nf:ℂ)*spinHeat Ω/4=
      ((-11+(ns:ℂ)/2+2*(nf:ℂ))/12)*curvNorm Ω:=by
  obtain ⟨V,S⟩:=genuine_spin_weights Ω H
  rw [V,S,scalarHeat];ring

theorem actual_smooth_SYM {N:ℕ}(B:Connection N Smooth)(x:Point):fullHeat (realOmega B x)=0:=
  full_cancellation _ (genuine_curv_skew B x)
#print axioms genuine_spin_weights
#print axioms general_field_content
#print axioms actual_smooth_SYM
end AdS5CFT4.Gauge.Background
