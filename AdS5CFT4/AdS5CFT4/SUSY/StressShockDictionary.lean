import AdS5CFT4.SUSY.StressReggeSheet
import AdS5CFT4.SUSY.TransverseShockGreen
import AdS5CFT4.Protected.GravitonNormalizedPole

/-! # Single stress-exchange shock-wave dictionary with absolute Ward units
With z=σ exp ρ and zbar=σ exp(−ρ), fixed ρ>0, take an actual winding
around z=1 before σ→0+. No full chaos exponent, eikonal resummation,
Regge-trajectory intercept, or stress dominance at finite gap is claimed. -/
open Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.StressRegge
open ShockH3
def z (r s:ℝ):=s*exp r
def b (r s:ℝ):=s*exp (-r)
def first (D O C r s:ℝ):=blockEU D O C (z r s) (b r s)
def second (D O C r s:ℝ):=blockPath D O C (1-z r s) (b r s) (2*π)
def coeff (D O C:ℝ):ℂ:=80*Complex.I*D*O/(C*(π:ℂ)^2)

theorem order {r:ℝ}(p:0<r):exp (-r)<exp r:=exp_lt_exp.mpr (by linarith)

theorem kin {r s:ℝ}(p:0<r)(h:0<s):
    (s:ℂ)*(b r s:ℂ)/((z r s:ℂ)*(z r s-b r s))=
    ((decay r/(2*sinh r):ℝ):ℂ):=by
  have T:exp r*exp (-r)=1:=by rw [←exp_add];simp
  have K:decay r=exp (-r)^2:=by unfold decay;rw [sq,←exp_add];congr 1;ring
  have nz:exp r-exp (-r)≠0:=sub_ne_zero.mpr (order p).ne'
  rw [←Complex.ofReal_sub,←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_div,Complex.ofReal_inj]
  rw [K,Real.sinh_eq];unfold z b
  rw [←mul_sub]
  have H:exp (-r)/(exp r*(exp r-exp (-r)))=exp (-r)^2/(exp r-exp (-r)):=by
    field_simp [nz,(exp_pos _).ne']
    linear_combination -T
  calc
    _=exp (-r)/(exp r*(exp r-exp (-r))):=by field_simp [h.ne',nz,(exp_pos _).ne'] <;>ring
    _=_:=by rw [H];ring

theorem shape (D O C:ℝ){r s:ℝ}(p:0<r)(h:0<s):
    (s:ℂ)*jump D O C (z r s) (b r s)=
    ((20*Complex.I*D*O)/(3*C*(π:ℂ)^3))*((decay r/(2*sinh r):ℝ):ℂ)*
      ((z r s:ℂ)^2-6*(z r s:ℂ)+6):=by
  rw [←kin p h];unfold jump;ring

theorem slope (D O C:ℝ){r:ℝ}(p:0<r):
    Tendsto (fun s:ℝ↦(s:ℂ)*jump D O C (z r s) (b r s)) (𝓝[>] 0) (𝓝 (coeff D O C*green r)):=by
  have H:ContinuousAt (fun s:ℝ↦((20*Complex.I*D*O)/(3*C*(π:ℂ)^3))*((decay r/(2*sinh r):ℝ):ℂ)*
    ((z r s:ℂ)^2-6*(z r s:ℂ)+6)) 0:=by unfold z;fun_prop
  have K:=H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  unfold z at K;simp only [zero_mul,Complex.ofReal_zero,zero_pow (by decide : 2≠0),mul_zero,sub_zero,zero_add] at K
  have E:((20*Complex.I*D*O)/(3*C*(π:ℂ)^3))*((decay r/(2*sinh r):ℝ):ℂ)*6=coeff D O C*green r:=by
    unfold coeff green;push_cast
    simp only [div_eq_mul_inv,mul_inv_rev,inv_pow];ring
  rw [E] at K;apply K.congr';filter_upwards [self_mem_nhdsWithin] with s (h:0<s);exact (shape D O C p h).symm

private theorem first_alg (s A B M F1 F2:ℂ)(h:s≠0)(q:A-B≠0):
    s^2*M*(A*B/(A-B))*((s*A)^3*F1-(s*B)^3*F2)=
    s*(M*((s*A)*(s*B)/((s*A)-(s*B)))*((s*A)^3*F1-(s*B)^3*F2)):=by
  rw [←mul_sub];field_simp [h,q] <;>ring

set_option maxHeartbeats 600000 in
theorem first_vanish (D O C:ℝ){r:ℝ}(p:0<r):
    Tendsto (fun s:ℝ↦(s:ℂ)*first D O C r s) (𝓝[>] 0) (𝓝 0):=by
  let A:ℂ:=exp r
  let B:ℂ:=exp (-r)
  have E:A-B≠0:=by apply sub_ne_zero.mpr;dsimp [A,B];exact_mod_cast (order p).ne'
  let g (s:ℝ):ℂ:=(s:ℂ)^2*(-(D*O:ℂ)/(9*C*(π:ℂ)^4))*(A*B/(A-B))*
    (((s:ℂ)*A)^3*F (s*A)-((s:ℂ)*B)^3*F (s*B))
  have fc:ContinuousAt F 0:=(gauss_an (by simp)).continuousAt
  have AA:ContinuousAt (fun s:ℝ↦ F ((s:ℂ)*A)) 0:=fc.comp_of_eq (by fun_prop) (by simp)
  have BB:ContinuousAt (fun s:ℝ↦ F ((s:ℂ)*B)) 0:=fc.comp_of_eq (by fun_prop) (by simp)
  have SA:ContinuousAt (fun s:ℝ↦(s:ℂ)*A) 0:=Complex.continuous_ofReal.continuousAt.mul continuousAt_const
  have SB:ContinuousAt (fun s:ℝ↦(s:ℂ)*B) 0:=Complex.continuous_ofReal.continuousAt.mul continuousAt_const
  have G:ContinuousAt g 0:=((Complex.continuous_ofReal.continuousAt.pow 2).mul continuousAt_const |>.mul continuousAt_const).mul
    (((SA.pow 3).mul AA).sub ((SB.pow 3).mul BB))
  have T:=G.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0));rw [show g 0=0 by simp [g]] at T
  apply T.congr';filter_upwards [self_mem_nhdsWithin] with s (hs:0<s)
  have S:(s:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hs.ne'
  simpa only [g,first,blockEU,z,b,Complex.ofReal_mul,A,B] using
    first_alg (s:ℂ) A B (-(D*O:ℂ)/(9*C*(π:ℂ)^4)) (F ((s:ℂ)*A)) (F ((s:ℂ)*B)) S E

theorem regge (D O C:ℝ){r:ℝ}(p:0<r):
    Tendsto (fun s:ℝ↦(s:ℂ)*second D O C r s) (𝓝[>] 0) (𝓝 (coeff D O C*green r)):=by
  have T:=(slope D O C p).add (first_vanish D O C p);rw [add_zero] at T
  apply T.congr';have za:ContinuousAt (z r) 0:=by unfold z;fun_prop
  have bb:ContinuousAt (b r) 0:=by unfold b;fun_prop
  have Z:z r 0<1:=by simp [z]
  have B:b r 0<1:=by simp [b]
  filter_upwards [self_mem_nhdsWithin,(za.eventually_lt continuousAt_const Z).filter_mono nhdsWithin_le_nhds,
    (bb.eventually_lt continuousAt_const B).filter_mono nhdsWithin_le_nhds] with s (hs:0<s) hz hb
  have P:0<z r s:=mul_pos hs (exp_pos _)
  have Q:0<b r s:=mul_pos hs (exp_pos _)
  have W:=wound D O C (r:=1-z r s) (b:=b r s) (by linarith) (by linarith) Q hb
  push_cast at W;rw [sub_sub_cancel] at W;unfold first second
  linear_combination -(s:ℂ)*W

/-- Independent finite-color central charge of the N=4 multiplet. -/
def Csu (N:ℕ):ℝ:=40*(AdS5CFT4.Gauge.Anomaly.fromR_C (AdS5CFT4.Gauge.Anomaly.adjointDim N):ℝ)/π^4
theorem su {N:ℕ}(n:1<N){r:ℝ}(p:0<r):
    Tendsto (fun s:ℝ↦(s:ℂ)*second 2 2 (Csu N) r s) (𝓝[>] 0)
    (𝓝 ((32*(π:ℂ)^2*Complex.I/((N:ℂ)^2-1))*green r)):=by
  have K:(AdS5CFT4.Gauge.Anomaly.fromR_C (AdS5CFT4.Gauge.Anomaly.adjointDim N):ℝ)=((N:ℝ)^2-1)/4:=
    by exact_mod_cast (AdS5CFT4.Gauge.Anomaly.exact_su_colour_factor N (by omega)).2
  have V:coeff 2 2 (Csu N)=32*(π:ℂ)^2*Complex.I/((N:ℂ)^2-1):=by
    unfold coeff Csu;rw [K];push_cast
    simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
    field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero] <;>ring
  rw [←V];exact regge 2 2 (Csu N) p

/-- The same BPS stress Ward square as the independent Witten graviton pole. -/
theorem ward2222 (C:ℝ):
    -(2*2:ℝ)/(9*C*π^4)= -AdS5CFT4.Protected.Witten.Graviton.wardUnitSquared C/4:=by
  unfold AdS5CFT4.Protected.Witten.Graviton.wardUnitSquared AdS5CFT4.Protected.Witten.BF.normC
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
  field_simp [pi_ne_zero] <;>ring

#print axioms regge
#print axioms su
#print axioms ward2222
end AdS5CFT4.SUSY.StressRegge
