import AdS5CFT4.Gauge.SKShearBranches
/-! Two real-time exterior sources and actual selected HH analytic modes.
Incoming-positive mode's left factor q and outgoing-negative factor q⁻¹
were obtained from the actual Kruskal logarithmic continuation. Solve the
literal two-by-two source system, not a postulated Bose response matrix. -/
noncomputable section
namespace AdS5CFT4.Gauge.SKShear
open Real

def n(q:ℝ):ℝ:=q^2/(1-q^2)
def c(q:ℝ):ℝ:=q/(1-q^2)
def a(q:ℝ)(JR JL:ℂ):ℂ:=(JR-(q:ℂ)*JL)/(1-(q:ℂ)^2)
def b(q:ℝ)(JR JL:ℂ):ℂ:=((q:ℂ)*JL-(q:ℂ)^2*JR)/(1-(q:ℂ)^2)

theorem q_range {α:ℝ}(h:0<α):0<thermalQ α ∧ thermalQ α<1:=by
  unfold thermalQ;exact ⟨exp_pos _,exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) h)⟩

theorem qden {q:ℝ}(q0:0<q)(q1:q<1):1-(q:ℂ)^2≠0:=by
  have H:1-q^2>0:=by nlinarith [mul_pos q0 (sub_pos.mpr q1)]
  exact_mod_cast H.ne'

theorem actual_sources {q:ℝ}(q0:0<q)(q1:q<1)(JR JL:ℂ):
    a q JR JL+b q JR JL=JR ∧ (q:ℂ)*a q JR JL+((q:ℂ)⁻¹)*b q JR JL=JL:=by
  unfold a b
  constructor <;>field_simp [qden q0 q1,Complex.ofReal_ne_zero.mpr q0.ne'] <;>ring

theorem unique_sources {q:ℝ}(q0:0<q)(q1:q<1)(JR JL A B:ℂ)
    (R:A+B=JR)(L:(q:ℂ)*A+(q:ℂ)⁻¹*B=JL):A=a q JR JL ∧ B=b q JR JL:=by
  constructor
  · unfold a;field_simp [qden q0 q1]
    rw [←R,←L];ring_nf;field_simp [Complex.ofReal_ne_zero.mpr q0.ne'];ring
  · have E:JR=A+B:=R.symm
    have P:= (actual_sources q0 q1 JR JL).1
    have H:A=a q JR JL:=by unfold a;field_simp [qden q0 q1];rw [←R,←L];ring_nf;field_simp [Complex.ofReal_ne_zero.mpr q0.ne'];ring
    rw [←H] at P;linear_combination R-P

theorem n_relations {q:ℝ}(q0:0<q)(q1:q<1):0≤n q ∧ q*c q=n q ∧ c q/q=1+n q ∧ c q^2=n q*(1+n q):=by
  have D:0<1-q^2:=by nlinarith [mul_pos q0 (sub_pos.mpr q1)]
  unfold n c
  exact ⟨by positivity,by ring,by field_simp [D.ne',q0.ne'];ring,by field_simp [D.ne'];ring⟩

theorem physical_bose {α:ℝ}(h:0<α):n (thermalQ α)=1/(exp (2*π*α)-1):=by
  obtain ⟨q0,q1⟩:=q_range h
  unfold n thermalQ
  rw [←exp_natCast_mul]
  norm_num
  have E:2*(π*α)=2*π*α:=by ring
  rw [E,exp_neg]
  have D:1<exp (2*π*α):=one_lt_exp_iff.mpr (by positivity)
  field_simp [(exp_pos _).ne',(sub_pos.mpr D).ne'] <;> ring

def rightMode (q:ℝ)(JR JL fR fA:ℂ):ℂ:=a q JR JL*fR+b q JR JL*fA
def leftMode (q:ℝ)(JR JL fR fA:ℂ):ℂ:=(q:ℂ)*a q JR JL*fR+(q:ℂ)⁻¹*b q JR JL*fA

theorem right_matrix {q:ℝ}(q0:0<q)(q1:q<1)(JR JL fR fA:ℂ):
    rightMode q JR JL fR fA=((1+(n q:ℂ))*fR-(n q:ℂ)*fA)*JR+
      (c q:ℂ)*(fA-fR)*JL:=by
  have D:1-q^2≠0:=by exact_mod_cast qden q0 q1
  unfold rightMode a b n c
  push_cast
  field_simp [qden q0 q1];ring

theorem left_matrix {q:ℝ}(q0:0<q)(q1:q<1)(JR JL fR fA:ℂ):
    leftMode q JR JL fR fA=(c q:ℂ)*(fR-fA)*JR+
      ((1+(n q:ℂ))*fA-(n q:ℂ)*fR)*JL:=by
  unfold leftMode a b n c
  push_cast
  field_simp [qden q0 q1,Complex.ofReal_ne_zero.mpr q0.ne'];ring
#print axioms actual_sources
#print axioms unique_sources
#print axioms physical_bose
#print axioms right_matrix
#print axioms left_matrix
end AdS5CFT4.Gauge.SKShear
