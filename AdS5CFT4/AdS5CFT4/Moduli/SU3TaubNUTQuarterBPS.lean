import AdS5CFT4.Moduli.SU3TaubNUTBosonicSpectrum
noncomputable section
namespace AdS5CFT4.Moduli.SU3TaubNUTQuarterBPS
open Real Set MeasureTheory Filter
open SU3TaubNUTSpectrum
open scoped BigOperators Topology

def A (q a r:ℝ):ℝ:=a-q*(1+1/r)
def p (q a r:ℝ):ℝ:=psi (q-1) (a-q) r
/-- Literal first-order twisted radial equation (source Eq74). -/
theorem actual_BPS {r:ℝ}(hr:0<r)(q a:ℝ):
    HasDerivAt (fun x=>x*p q a x) (-A q a r*r*p q a r) r:=by
  have D:=(actual_radial_jets hr (q-1) (a-q)).1
  apply ((hasDerivAt_id r).mul D).congr_deriv
  unfold p A psi1 psi
  simp only [id_eq]
  rw [Real.rpow_sub hr (q-1) 1,Real.rpow_one]
  field_simp [hr.ne'] <;> ring

def normIntegral(j k:ℝ):ℝ:=∫r in Ioi (0:ℝ),Rho j k r
/-- Same actual radial density, nonzero angular normalization factors cancel. -/
theorem true_L2_iff {j k:ℝ}(hj:0≤j):IntegrableOn (Rho j k) (Ioi 0)↔0<k:=by
  constructor
  · intro H
    by_contra! hk
    have D:IntegrableOn (fun _r:ℝ=>(1:ℝ)) (Ioi 1):=by
      have S:Ioi (1:ℝ) ⊆ Ioi 0:=by intro r hr;exact lt_trans (by norm_num : (0:ℝ)<1) (show 1<r from hr)
      apply (H.mono_set S).mono' (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr1:1<r:=hr
      have hp:0<r:=zero_lt_one.trans hr1
      have X:1≤r^(2*j+2):=by
        simpa using Real.rpow_le_rpow_of_exponent_le hr1.le (show (0:ℝ)≤2*j+2 by linarith)
      have Y:0≤r^(2*j+1):=Real.rpow_nonneg hp.le _
      have E:1≤exp (-(2*k*r)):=by
        have P:0≤ -(2*k*r):=by nlinarith [mul_nonpos_of_nonpos_of_nonneg hk hp.le]
        simpa using Real.exp_le_exp.mpr P
      have B:1≤Rho j k r:=by
        rw [rho_expansion hp]
        have B1:=mul_le_mul X E (by norm_num) (by linarith)
        nlinarith [mul_nonneg Y (Real.exp_pos (-(2*k*r))).le]
      simpa [Real.norm_eq_abs,abs_of_nonneg (show 0≤Rho j k r by linarith)] using B
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (a:=1) (s:=0) (by norm_num) (by simpa using D)
  · intro hk;exact (actual_L2 hj hk).1

theorem physical_L2_wall {q a:ℝ}(hq:1≤q):
    IntegrableOn (Rho (q-1) (a-q)) (Ioi 0)↔q<a:=by
  rw [true_L2_iff (show 0≤q-1 by linarith)];exact sub_pos

lemma first_moment_density {r:ℝ}(hr:0<r)(j k:ℝ):
    r*Rho j k r=Rho (j+1/2) k r:=by
  rw [rho_expansion hr,rho_expansion hr]
  rw [show 2*(j+1/2)+2=(2*j+2)+1 by ring,
    show 2*(j+1/2)+1=(2*j+1)+1 by ring]
  rw [Real.rpow_add hr (2*j+2) 1,Real.rpow_add hr (2*j+1) 1,Real.rpow_one];ring

/-- Original Gamma normalization factored before taking ratios. -/
lemma norm_factor {j k:ℝ}(hj:0≤j)(hk:0<k):
    normIntegral j k=(1/(2*k))^(2*j+2)*Gamma (2*j+2)*(1+(1/(2*k))*(2*j+2)):=by
  have T:0<1/(2*k):=by positivity
  have P:0<2*j+2:=by linarith
  rw [normIntegral,(actual_L2 hj hk).2,show 2*j+3=2*j+2+1 by ring,
    Real.rpow_add T,Real.rpow_one,Real.Gamma_add_one P.ne'];ring

def meanR(j k:ℝ):ℝ:=(∫r in Ioi (0:ℝ),r*Rho j k r)/normIntegral j k

theorem actual_mean_integrable {j k:ℝ}(hj:0≤j)(hk:0<k):
    IntegrableOn (fun r=>r*Rho j k r) (Ioi 0):=by
  exact ((actual_L2 (j:=j+1/2) (by linarith) hk).1).congr_fun
    (fun r hr=>(first_moment_density hr j k).symm) measurableSet_Ioi

theorem actual_mean {q a:ℝ}(hq:1≤q)(ha:q<a):
    meanR (q-1) (a-q)=q/(a-q)*(1+1/(2*a)):=by
  have hk:0<a-q:=sub_pos.mpr ha
  have hj:0≤q-1:=by linarith
  have ht:0<1/(2*(a-q)):=by positivity
  have hu:0<2*q:=by linarith
  have hA:0<a:=by linarith
  unfold meanR
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr=>first_moment_density hr (q-1) (a-q))]
  change normIntegral (q-1+1/2) (a-q)/normIntegral (q-1) (a-q)=_
  rw [norm_factor (show 0≤q-1+1/2 by linarith) hk,norm_factor hj hk]
  rw [show 2*(q-1+1/2)+2=2*q+1 by ring,show 2*(q-1)+2=2*q by ring,
    Real.rpow_add ht,Real.rpow_one,Real.Gamma_add_one hu.ne']
  have G:0<Gamma (2*q):=Real.Gamma_pos_of_pos hu
  have W:0<(1/(2*(a-q)))^(2*q):=Real.rpow_pos_of_pos ht _
  have J:0<1+(1/(2*(a-q)))*(2*q):=by positivity
  field_simp [hk.ne',hA.ne',G.ne',W.ne',J.ne'] <;> ring

theorem mean_near_wall {q a B:ℝ}(hq:1≤q)(ha:q<a)(hB:0<B)(hclose:a-q<q/B):
    B < meanR (q-1) (a-q):=by
  rw [actual_mean hq ha]
  have d:0<a-q:=sub_pos.mpr ha
  have hp:0<a:=by linarith
  have Q:B<q/(a-q):=(lt_div_iff₀ d).2 (by
    have z: (a-q)*B<q:=(lt_div_iff₀ hB).1 hclose
    linarith)
  have U:0<q/(a-q):=by positivity
  have V:0<1/(2*a):=by positivity
  nlinarith [mul_pos U V]

theorem binding_energy(q a:ℝ): (a^2+q^2)/2-a*q=(a-q)^2/2:=by ring
#print axioms actual_BPS
#print axioms physical_L2_wall
#print axioms actual_mean_integrable
#print axioms actual_mean
#print axioms mean_near_wall
end AdS5CFT4.Moduli.SU3TaubNUTQuarterBPS
