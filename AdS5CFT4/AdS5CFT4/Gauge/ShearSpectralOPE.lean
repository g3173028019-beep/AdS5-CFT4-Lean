import AdS5CFT4.SUSY.ColliderStressFree
import Mathlib.Tactic
/-! # Independent four-dimensional thermal stress OPE calibration
Use the actual free SYM polarization amplitudes, not the black-brane
answer, to determine both energy-flux tensors and the unique ratio of
three parity-even stress structures. The conversion from these structures
to the collider and the Fourier-projected Osborn–Petkou OPE is the
specified CFT input (arXiv:1612.00609 eq.67; 0903.3946 eq.33).
Nonrenormalization, the OPE remainder and absence of other thermal
one-point contributions at dimension ≤4 are not implied by this result. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.OPE
open AdS5CFT4.SUSY.StressCollider Real
open scoped Topology
def den (a b c:ℝ):=14*a-2*b-5*c
def t₂ (a b c:ℝ):=5/2*(156*a+48*b-36*c)/den a b c
def t₄ (a b c:ℝ):=15/2*(-81*a-32*b+20*c)/den a b c
def uvRead (p a b c:ℝ):= -18*(a+b)/den a b c*p
def geom (p t:ℝ):=p*sqrt (1-t^2)
theorem static_contact (p:ℝ):-(deriv (deriv (geom p)) 0)=p:=by
  have d {t:ℝ} (h:1-t^2>0):HasDerivAt (geom p) (-p*t/sqrt (1-t^2)) t:=by
    unfold geom
    have e:=(((hasDerivAt_pow 2 t).const_sub 1).sqrt h.ne').const_mul p
    apply e.congr_deriv;norm_num;field_simp [(sqrt_pos.mpr h).ne'] <;>ring
  have g:∀ᶠ t:ℝ in 𝓝 0,deriv (geom p) t= -p*t/sqrt (1-t^2):=by
    have c:ContinuousAt (fun t:ℝ=>1-t^2) 0:=by fun_prop
    filter_upwards [c.tendsto.eventually (Ioi_mem_nhds (by norm_num:(0:ℝ)<1-0^2))] with t h;exact (d h).deriv
  have P:=(((hasDerivAt_id (0:ℝ)).const_mul (-p)).div (((hasDerivAt_pow 2 (0:ℝ)).const_sub 1).sqrt (by norm_num)) (by norm_num))
  have e:=P.congr_of_eventuallyEq g
  rw [e.deriv];norm_num
def energy (s t:ℝ) (p:Polar):ℝ:=N p+s*(b p-N p/3)+t*(a p-2*N p/15)
def ensemble (Nc:ℕ) (p:Polar):ℝ:=((Nc:ℝ)^2-1)*(6*centralScalar*scalarFlux p+4*centralWeyl*fermionFlux p+centralVector*vectorFlux p)
private def pt:Polar:=⟨1,-1,0,0,0,0⟩
private def pv:Polar:=⟨0,0,0,0,1,0⟩
theorem shape_extracted {Nc:ℕ} (hn:2≤Nc) {s t:ℝ}
   (cal:∀p:Polar,trace p=0→((Nc:ℝ)^2-1)/4*energy s t p=ensemble Nc p):
   s=0 ∧ t=0:=by
  have nz:((Nc:ℝ)^2-1)/4≠0:=by
    have h:2≤(Nc:ℝ):=by exact_mod_cast hn
    nlinarith [sq_nonneg ((Nc:ℝ)-2)]
  have each (p:Polar) (h:trace p=0):energy s t p=N p:=by
    apply mul_left_cancel₀ nz;rw [cal p h];unfold ensemble
    rw [finite_isotropic p h Nc,c_total];ring
  have a:=each pt (by norm_num [pt,trace]);have b:=each pv (by norm_num [pv,trace])
  norm_num [pt,pv,energy,AdS5CFT4.SUSY.StressCollider.a,AdS5CFT4.SUSY.StressCollider.b,N] at a b
  constructor <;>linarith
theorem three_shapes {a b c:ℝ} (d:den a b c≠0) (s:t₂ a b c=0) (t:t₄ a b c=0):
    16*b=17*a ∧ 16*c=92*a:=by
  unfold t₂ at s;unfold t₄ at t;field_simp [d] at s t
  constructor <;>linarith
theorem field_theory {N:ℕ} (hn:2≤N) {a b c:ℝ} (d:den a b c≠0)
    (cal:∀p:Polar,trace p=0→((N:ℝ)^2-1)/4*energy (t₂ a b c) (t₄ a b c) p=ensemble N p) (p:ℝ):
    16*b=17*a ∧ 16*c=92*a ∧ uvRead p a b c=11*p/5 ∧ uvRead p a b c-(-(deriv (deriv (geom p)) 0))=6*p/5:=by
  obtain ⟨a0,b0⟩:=shape_extracted hn cal;obtain ⟨s,t⟩:=three_shapes d a0 b0
  have q:uvRead p a b c=11*p/5:=by unfold uvRead;field_simp [d];unfold den;linear_combination (-17*p/4)*s+(55*p/16)*t
  refine ⟨s,t,q,?_⟩;rw [static_contact,q];ring
#print axioms static_contact
#print axioms field_theory
end AdS5CFT4.Gauge.ShearSpectral.OPE
