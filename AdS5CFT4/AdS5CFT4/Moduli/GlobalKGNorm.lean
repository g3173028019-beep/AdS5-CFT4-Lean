import AdS5CFT4.Moduli.GlobalKGJacobiWeight
/-! Exact radial Jacobi norms in the physical AdS5 Klein–Gordon
measure. The base is measured Beta and the step is the genuine
weighted Green relation, not assumed Jacobi normalization.
Standard Δ≥2 log-free branch (no alternative BF boundary conditions).
All amplitudes correspond to P_n(0)=1. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG
open Real Filter Set Polynomial MeasureTheory
open scoped Topology Polynomial BigOperators Interval

def genericNorm(A B:ℝ)(n:ℕ):ℝ:=
  (n.factorial:ℝ)*Gamma A^2*Gamma (n+B)/
    ((2*n+A+B-1)*Gamma (n+A)*Gamma (n+A+B-1))

theorem generic_norm_base {A B:ℝ}(ap:0<A)(bp:0<B)(sp:1<A+B):
    genericNorm A B 0=Gamma A*Gamma B/Gamma (A+B):=by
  unfold genericNorm
  norm_num
  have p:0<A+B-1:=by linarith
  have e:Gamma (A+B)=(A+B-1)*Gamma (A+B-1):=by
    convert Gamma_add_one p.ne' using 1 <;> congr 1 <;> ring
  rw [e]
  field_simp [(Gamma_pos_of_pos ap).ne',(Gamma_pos_of_pos p).ne',p.ne']
  <;>ring

theorem generic_norm_step {A B:ℝ}(ap:0<A)(bp:0<B)(sp:1<A+B)(n:ℕ):
    genericNorm A B (n+1)=((n:ℝ)+1)*(n+A+B)/A^2*genericNorm (A+1) (B+1) n:=by
  unfold genericNorm
  simp only [Nat.factorial_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  rw [show (n:ℝ)+1+B=n+(B+1) by ring,
    show (n:ℝ)+1+A=n+(A+1) by ring,
    show 2*((n:ℝ)+1)+A+B-1=2*n+(A+1)+(B+1)-1 by ring,
    Gamma_add_one ap.ne',
    show (n:ℝ)+(A+1)+(B+1)-1=(n+1+A+B-1)+1 by ring,
    Gamma_add_one (show (n:ℝ)+1+A+B-1≠0 by linarith [show 0≤(n:ℝ) by positivity]),
    show (n:ℝ)+1+A+B-1=n+A+B by ring]
  have c:0<(n:ℝ)+A+B:=by positivity
  have t:0<2*(n:ℝ)+(A+1)+(B+1)-1:=by linarith [show 0≤(n:ℝ) by positivity]
  have p:0<(n:ℝ)+(A+1):=by positivity
  field_simp [ap.ne',c.ne',t.ne',(Gamma_pos_of_pos c).ne',(Gamma_pos_of_pos p).ne']
  ring_nf
  rw [show (n:ℝ)*Gamma (n+A+B)*2+A*Gamma (n+A+B)+B*Gamma (n+A+B)+Gamma (n+A+B)=
    (1+2*n+A+B)*Gamma (n+A+B) by ring]
  field_simp [(Gamma_pos_of_pos c).ne',show 1+2*(n:ℝ)+A+B≠0 by positivity]
  <;>ring

def closedNorm(Δ:ℝ)(l n:ℕ):ℝ:=genericNorm ((l:ℝ)+2) (Δ-1) n

theorem norm_formula {Δ:ℝ}(hp:2≤Δ)(l n:ℕ):
    jacobiNorm Δ l n=closedNorm Δ l n:=by
  induction n generalizing Δ l with
  | zero =>
    rw [norm_ground hp,closedNorm,generic_norm_base (by positivity)
      (by linarith) (by linarith [show 0≤(l:ℝ) by positivity])]
    congr 1
    ring
  | succ n ih =>
    rw [norm_recurrence hp,ih (by linarith : 2≤Δ+1)]
    unfold closedNorm
    rw [generic_norm_step (by positivity) (by linarith)
      (by linarith [show 0≤(l:ℝ) by positivity])]
    unfold eigen
    push_cast
    rw [show (l:ℝ)+1+2=(l+2)+1 by ring,show Δ+1-1=(Δ-1)+1 by ring]
    ring

theorem norm_positive {Δ:ℝ}(hp:2≤Δ)(l n:ℕ):0<jacobiNorm Δ l n:=by
  rw [norm_formula hp]
  unfold closedNorm genericNorm
  have D:0<Δ-1:=by linarith
  have E:0<(l:ℝ)+2+(Δ-1)-1:=by linarith [show 0≤(l:ℝ) by positivity]
  have F:0<2*(n:ℝ)+((l:ℝ)+2)+(Δ-1)-1:=by linarith [show 0≤(n:ℝ) by positivity]
  have G:0<(n:ℝ)+((l:ℝ)+2)+(Δ-1)-1:=by linarith [show 0≤(n:ℝ) by positivity]
  have A:0<(l:ℝ)+2:=by positivity
  have B:0<(n:ℝ)+(Δ-1):=by positivity
  have C:0<(n:ℝ)+((l:ℝ)+2):=by positivity
  exact div_pos (mul_pos (mul_pos (by positivity) (pow_pos (Gamma_pos_of_pos A) 2)) (Gamma_pos_of_pos B))
    (mul_pos (mul_pos F (Gamma_pos_of_pos C)) (Gamma_pos_of_pos G))

/-- Literal radial KG integrand has the measured Jacobi weight, with
all factors of x and 1−x from the original compact chart. -/
theorem metric_norm_integrand {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1)(Δ:ℝ)(l n:ℕ):
    KGweight L x*(mode Δ l n x)^2=(L^3/2)*crossWeight Δ l n n x:=by
  have hp:0<1-x:=sub_pos.mpr xh
  unfold KGweight mode crossWeight radialWeight AdS4CFT3.GlobalSpectrum.prefactor
  have h1:(x^((l:ℝ)/2))^2=x^(l:ℝ):=by
    rw [←rpow_two,←rpow_mul xp.le];congr 1;ring
  have h2:((1-x)^(Δ/2))^2=(1-x)^Δ:=by
    rw [←rpow_two,←rpow_mul hp.le];congr 1;ring
  have h3:x*x^(l:ℝ)=x^((l:ℝ)+1):=by rw [rpow_add_one xp.ne'];ring
  have h4:(1-x)^Δ/(1-x)^2=(1-x)^(Δ-2):=by rw [rpow_sub hp,rpow_two]
  rw [mul_pow,mul_pow,h1,h2,←h3,←h4]
  field_simp [hp.ne'] <;>ring

theorem actual_measured_norm {L Δ:ℝ}(lp:0<L)(hp:2≤Δ)(l n:ℕ):
    (∫x in (0:ℝ)..1,KGweight L x*(mode Δ l n x)^2)=(L^3/2)*closedNorm Δ l n:=by
  rw [←norm_formula hp]
  unfold jacobiNorm
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  exact metric_norm_integrand lp hx.1 hx.2 Δ l n

/-- Selected positive-frequency KG norm with unit-normalized angular
mode; the temporal factor 2ω is the standard complex KG product convention.
The temporal oscillation is already derived from actual time derivatives. -/
def measuredKGnorm(L Δ:ℝ)(l n:ℕ):ℝ:=
  2*omega Δ l n*(∫x in (0:ℝ)..1,KGweight L x*(mode Δ l n x)^2)

theorem positive_measured_KGnorm {L Δ:ℝ}(lp:0<L)(hp:2≤Δ)(l n:ℕ):
    measuredKGnorm L Δ l n=omega Δ l n*L^3*closedNorm Δ l n ∧
    0<measuredKGnorm L Δ l n:=by
  rw [measuredKGnorm,actual_measured_norm lp hp]
  constructor
  · ring
  · rw [←norm_formula hp]
    have hω:0<omega Δ l n:=by
      unfold omega
      have d:0<Δ:=by linarith
      positivity
    exact mul_pos (by positivity) (mul_pos (by positivity) (norm_positive hp l n))

#print axioms norm_formula
#print axioms actual_measured_norm
#print axioms positive_measured_KGnorm
end AdS5CFT4.Moduli.GlobalKG
