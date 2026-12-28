import AdS5CFT4.Gauge.GlobalBreathingJacobiTriangular
import AdS5CFT4.Moduli.GlobalKGNorm
/-! Genuine all-degree, selected nonderivative scalar KK cubic
sum-frequency resonance selection. The angular triple must obey
its usual allowed triangle/parity (u≥0), and the nonextremal scalar
KK vertex has positive even dimension deficit (v+1≥1). With the
actual global AdS5 metric volume the regular radial polynomial test
then has degree strictly below the resonant outgoing mode. This is
not a statement about extremal or boundary vertices, derivative
interactions, general graviton exchange or full nonlinear stability. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalKKResonance
open Real Polynomial MeasureTheory AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Gauge.GlobalBreathing (degree_actual inner annihilate_polynomial)
open scoped Polynomial Interval

structure Label where
 Δ:ℝ
 l:ℕ
 n:ℕ
 hp:2≤Δ

def frequency(a:Label):ℝ:=omega a.Δ a.l a.n
def wave(a:Label)(x:ℝ):ℝ:=mode a.Δ a.l a.n x
/-- u is half the angular triangle excess; v+1 is half the
nonextremal scalar dimension deficit. These hypotheses refer to the
selected allowed angular/vertex channel, not all possible KK cubic terms. -/
def allowed(a b c:Label)(u v:ℕ):Prop:=
 a.l+b.l=c.l+2*u ∧ a.Δ+b.Δ=c.Δ+2*((v:ℝ)+1)

def test(a b:Label)(u v:ℕ):ℝ[X]:=poly a.Δ a.l a.n*poly b.Δ b.l b.n*X^u*(1-X)^v

theorem true_degree_bound(a b:Label)(u v:ℕ):
 (test a b u v).natDegree≤a.n+b.n+u+v:=by
 have A:(poly a.Δ a.l a.n).natDegree=a.n:=degree_actual (by linarith [a.hp]) a.l a.n
 have B:(poly b.Δ b.l b.n).natDegree=b.n:=degree_actual (by linarith [b.hp]) b.l b.n
 have H:(1-X:ℝ[X]).natDegree≤1:=
  (natDegree_sub_le (1:ℝ[X]) X).trans (by simp)
 unfold test
 exact natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le A.le B.le)
   (by simp)) (by simpa using natDegree_pow_le_of_le v H)

theorem true_resonance_index(a b c:Label)(u v:ℕ)(h:allowed a b c u v)
 (hr:frequency c=frequency a+frequency b):c.n=a.n+b.n+u+v+1:=by
 obtain ⟨K,D⟩:=h
 have K':(a.l:ℝ)+b.l=c.l+2*(u:ℝ):=by exact_mod_cast K
 unfold frequency omega at hr
 have E:(c.n:ℝ)=a.n+b.n+u+v+1:=by linarith
 exact_mod_cast E

/-- The actual invariant ten-to-five reduced scalar local cubic
radial density uses √−g=L⁵x/[2(1−x)^3], **not** the KG time-slice
weight. All true radial prefactors are retained before reducing it
to the independently proved lower-polynomial annihilator. -/
theorem actual_cubic_density(a b c:Label)(u v:ℕ)(h:allowed a b c u v)
 (L:ℝ){x:ℝ}(hx:0<x)(h1:x<1):
 AdS5CFT4.Moduli.GlobalKG.volume L x*wave a x*wave b x*wave c x=
 L^5/2*(radialWeight c.Δ c.l x*(poly c.Δ c.l c.n).eval x*(test a b u v).eval x):=by
 obtain ⟨A,D⟩:=h
 have E:(a.l:ℝ)+b.l=c.l+2*(u:ℝ):=by exact_mod_cast A
 have Q:0<1-x:=sub_pos.mpr h1
 have X:x*x^((a.l:ℝ)/2)*x^((b.l:ℝ)/2)*x^((c.l:ℝ)/2)=x^((c.l:ℝ)+1)*x^u:=by
   rw [←rpow_natCast x u,←rpow_add hx]
   calc _=x^(1:ℝ)*x^((a.l:ℝ)/2)*x^((b.l:ℝ)/2)*x^((c.l:ℝ)/2):=by rw [rpow_one]
       _=_:=by rw [←rpow_add hx,←rpow_add hx,←rpow_add hx];congr 1;linarith
 have Y:(1-x)^(a.Δ/2)*(1-x)^(b.Δ/2)*(1-x)^(c.Δ/2)/(1-x)^3=
      (1-x)^(c.Δ-2)*(1-x)^v:=by
   rw [←rpow_natCast (1-x) v,←rpow_add Q,←rpow_add Q,←rpow_add Q,←rpow_natCast (1-x) 3,←rpow_sub Q]
   congr 1
   push_cast
   linarith
 unfold AdS5CFT4.Moduli.GlobalKG.volume wave mode AdS4CFT3.GlobalSpectrum.prefactor radialWeight test
 simp only [eval_mul,eval_pow,eval_X,eval_sub,eval_one]
 calc _=L^5/2*(x*x^((a.l:ℝ)/2)*x^((b.l:ℝ)/2)*x^((c.l:ℝ)/2))*
     ((1-x)^(a.Δ/2)*(1-x)^(b.Δ/2)*(1-x)^(c.Δ/2)/(1-x)^3)*
     (poly a.Δ a.l a.n).eval x*(poly b.Δ b.l b.n).eval x*(poly c.Δ c.l c.n).eval x:=by field_simp [Q.ne'] <;>ring
     _=_:=by rw [X,Y];ring

def cubicOverlap(L:ℝ)(a b c:Label):ℝ:=
 ∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.volume L x*wave a x*wave b x*wave c x

theorem actual_overlap(a b c:Label)(u v:ℕ)(h:allowed a b c u v)(L:ℝ):
 cubicOverlap L a b c=L^5/2*AdS5CFT4.Gauge.GlobalBreathing.inner c.Δ c.l c.n (test a b u v):=by
 unfold cubicOverlap AdS5CFT4.Gauge.GlobalBreathing.inner
 rw [←intervalIntegral.integral_const_mul]
 apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
 intro x hx
 exact actual_cubic_density a b c u v h L hx.1 hx.2

theorem physical_resonant_selection(a b c:Label)(u v:ℕ)(h:allowed a b c u v)
 (L:ℝ)(hr:frequency c=frequency a+frequency b):cubicOverlap L a b c=0:=by
 have K:=true_resonance_index a b c u v h hr
 have H:=true_degree_bound a b u v
 rw [actual_overlap a b c u v h,annihilate_polynomial c.hp c.l c.n _ (by omega),mul_zero]

/-- Multiply by any independent, already physically determined
angular overlap and nonderivative KK coupling constant. These need
not be zero; it is the actual radial resonant matrix element that
vanishes. -/
theorem selected_full_cubic(a b c:Label)(u v:ℕ)(h:allowed a b c u v)
 (L angular coupling:ℝ)(hr:frequency c=frequency a+frequency b):
 coupling*angular*cubicOverlap L a b c=0:=by rw [physical_resonant_selection a b c u v h L hr,mul_zero]

#print axioms true_resonance_index
#print axioms actual_cubic_density
#print axioms physical_resonant_selection
#print axioms selected_full_cubic
end AdS5CFT4.Protected.GlobalKKResonance
