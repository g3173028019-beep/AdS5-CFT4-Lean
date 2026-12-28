import AdS5CFT4.Gauge.RNSphereJTBoundaryCurve
import AdS5CFT4.Gauge.RNSphereJTThermal
/-! Actual small cutoff curve t=f(u), z=ε f'(u), f'>0.
The leading proper-length condition suffices for its K−1/√R
term; fixing the JT dilaton Dirichlet coefficient φ_r/ε is
the physical renormalized boundary prescription. Actual
derivative jets and limit yield the Schwarzian with its
absolute coefficient, without assuming the expansion of K. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNSphereJT
open Real Filter Set
open scoped Topology

def kTerm(p b c e:ℝ):ℝ:=p/speed p (e*b)+e^2*p*(p*c-b^2)/(speed p (e*b))^3
def schwarzian(p b c:ℝ):ℝ:=c/p-(3/2)*b^2/p^2

theorem actual_curve_jet {f df ddf:ℝ→ℝ}{u p b c e:ℝ}
    (Df:HasDerivAt f p u)(Ddf:HasDerivAt df b u)(Dddf:HasDerivAt ddf c u):
    HasDerivAt f p u ∧ HasDerivAt (fun u=>e*df u) (e*b) u ∧
      HasDerivAt (fun u=>e*ddf u) (e*c) u:=⟨Df,Ddf.const_mul _,Dddf.const_mul _⟩

theorem actual_curve_K {R p e:ℝ}(Rp:0<R)(pp:0<p)(ep:0<e)(b c:ℝ):
    sqrt R*extrinsic R (e*p) p (e*b) b (e*c)=kTerm p b c e:=by
  rw [actual_extrinsic Rp (mul_pos ep pp) pp]
  unfold kTerm
  ring

theorem exact_quotient {p e:ℝ}(pp:0<p)(en:e≠0)(b c:ℝ):
    (kTerm p b c e-1)/e^2=
      -b^2/(speed p (e*b)*(p+speed p (e*b)))+
        p*(p*c-b^2)/(speed p (e*b))^3:=by
  let v:=speed p (e*b)
  have vp:0<v:=speed_positive pp
  have V:v^2=p^2+(e*b)^2:=sq_sqrt (by positivity)
  have Q:(p-v)*(p+v)= -(e*b)^2:=by nlinarith
  have B:p/v-1= -(e*b)^2/(v*(p+v)):=by
    field_simp [vp.ne',(add_pos pp vp).ne']
    linear_combination Q
  unfold kTerm
  change (p/v+e^2*p*(p*c-b^2)/v^3-1)/e^2=_
  rw [show p/v+e^2*p*(p*c-b^2)/v^3-1=(p/v-1)+e^2*p*(p*c-b^2)/v^3 by ring,B]
  change (_:ℝ)= -b^2/(v*(p+v))+p*(p*c-b^2)/v^3
  field_simp [en,vp.ne',(add_pos pp vp).ne'] <;>ring

theorem speed_limit {p:ℝ}(pp:0<p)(b:ℝ):
    Tendsto (fun e:ℝ=>speed p (e*b)) (𝓝 0) (𝓝 p):=by
  have C:Continuous (fun e:ℝ=>speed p (e*b)):=by unfold speed;fun_prop
  simpa [speed,sqrt_sq pp.le] using C.continuousAt (x:=0) |>.tendsto

theorem actual_schwarzian_limit {p:ℝ}(pp:0<p)(b c:ℝ):
    Tendsto (fun e=> (kTerm p b c e-1)/e^2) (𝓝[>] 0) (𝓝 (schwarzian p b c)):=by
  have V:=speed_limit pp b
  have A:Tendsto (fun e=>speed p (e*b)*(p+speed p (e*b))) (𝓝 0) (𝓝 (p*(p+p))):=
    V.mul (V.const_add p)
  have B:Tendsto (fun e:ℝ=> -b^2/(speed p (e*b)*(p+speed p (e*b)))) (𝓝 0) (𝓝 (-b^2/(p*(p+p)))):=
    tendsto_const_nhds.div A (by positivity)
  have C:Tendsto (fun e:ℝ=>p*(p*c-b^2)/(speed p (e*b))^3) (𝓝 0) (𝓝 (p*(p*c-b^2)/p^3)):=
    tendsto_const_nhds.div (V.pow 3) (by positivity)
  have D: -(b^2)/(p*(p+p))+p*(p*c-b^2)/p^3=schwarzian p b c:=by
    unfold schwarzian
    field_simp [pp.ne'] <;>ring
  have E:=((B.add C).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  rw [D] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he
  exact (exact_quotient pp he.ne' b c).symm

def boundaryDensity(R G phi p b c e:ℝ):ℝ:=
  -(2*π^2)/(8*π*G)*(phi/e)*(sqrt R/(e*p)*speed p (e*b))*
    (extrinsic R (e*p) p (e*b) b (e*c)-1/sqrt R)

theorem actual_boundary_density {R G p e:ℝ}(Rp:0<R)(Gp:0<G)(pp:0<p)(ep:0<e)(phi b c:ℝ):
    boundaryDensity R G phi p b c e= -(2*π^2)/(8*π*G)*phi*(speed p (e*b)/p)*
      ((kTerm p b c e-1)/e^2):=by
  unfold boundaryDensity
  have E:=actual_curve_K Rp pp ep b c
  have S:0<sqrt R:=sqrt_pos.mpr Rp
  rw [show extrinsic R (e*p) p (e*b) b (e*c)=kTerm p b c e/sqrt R by
    apply (eq_div_iff S.ne').mpr
    linear_combination E]
  field_simp [S.ne',Gp.ne',pp.ne',ep.ne',pi_ne_zero] <;>ring

theorem actual_boundary_Schwarzian {R G p:ℝ}(Rp:0<R)(Gp:0<G)(pp:0<p)(phi b c:ℝ):
    Tendsto (boundaryDensity R G phi p b c) (𝓝[>] 0)
      (𝓝 (-(2*π^2)/(8*π*G)*phi*schwarzian p b c)):=by
  have V:Tendsto (fun e:ℝ=>speed p (e*b)) (𝓝[>] 0) (𝓝 p):=(speed_limit pp b).mono_left nhdsWithin_le_nhds
  have E:=((V.div_const p).mul (actual_schwarzian_limit pp b c)).const_mul (-(2*π^2)/(8*π*G)*phi)
  rw [div_self pp.ne',one_mul] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he
  rw [actual_boundary_density Rp Gp pp he]
  ring

theorem fixed_charge_JT_boundary {L G H p:ℝ}(Lp:0<L)(Gp:0<G)(Hp:0<H)(pp:0<p)(b c:ℝ):
    Tendsto (boundaryDensity (radiusSq L H) G (3*H^2*radiusSq L H) p b c) (𝓝[>] 0)
      (𝓝 (-coeff L G H*schwarzian p b c)):=by
  have E:=actual_boundary_Schwarzian (radiusSq_positive Lp Hp) Gp pp (3*H^2*radiusSq L H) b c
  rw [show -(2*π^2)/(8*π*G)*(3*H^2*radiusSq L H)= -coeff L G H by
    rw [neg_div,neg_mul];rw [actual_renormalized_GHY_coefficient]]
    at E
  exact E

#print axioms actual_curve_K
#print axioms exact_quotient
#print axioms actual_schwarzian_limit
#print axioms fixed_charge_JT_boundary
end AdS5CFT4.Gauge.RNSphereJT
