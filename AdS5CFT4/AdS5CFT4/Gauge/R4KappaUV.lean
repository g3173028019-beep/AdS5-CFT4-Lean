import AdS5CFT4.Gauge.R4KappaStaticFlux
/-! Selected static q² finite part of the actual boundary response
in the original holographic renormalization scheme of arXiv:0806.0788
Eq3.20 and Appendix A. All coefficients below divide out r0⁴.
The q² polynomial counterterms have no constant part left at UV.
We do not claim the complete renormalized higher-derivative action. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Kappa
open Real Set Filter
open scoped Topology
open AdS5CFT4.Gauge.R4Current (f interior_f)
def regularZ(u:ℝ):ℝ:=129*u^4-325*u^3+270*u^2-250*u+195-175/(1+u)
theorem actual_z_div {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    zD u/u=regularZ u:=by
  have P:1+u≠0:=by linarith [hu.1]
  unfold zD regularZ;field_simp [hu.1.ne',P] <;>ring
theorem actual_leading_finite {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    -(f u)/u*aD u-1/u= -1:=by
  have P:1+u≠0:=by linarith [hu.1]
  unfold aD f;field_simp [hu.1.ne',P];ring

def A1(p u:ℝ):ℝ:=u/2*(-600+25*u^2+44*p*u^3+1760*u^4-44*p*u^5-1185*u^6)
def B1(p u:ℝ):ℝ:=u/8*(-1800+179*u^2-768*p*u^3+5424*u^4+768*p*u^5-3387*u^6)
def BA1(u:ℝ):ℝ:=B1 0 u-A1 0 u
theorem actual_BA1(u:ℝ):BA1 u=75*u+79*u^3/8-202*u^5+1353*u^7/8:=by
  unfold BA1 B1 A1;ring
def mixedFinite(u:ℝ):ℝ:=-(f u)/u*zD u+BA1 u*aD u
def extendedMixed(u:ℝ):ℝ:= -(f u)*regularZ u+BA1 u*aD u
theorem actual_mixed_extension {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    mixedFinite u=extendedMixed u:=by
  unfold mixedFinite extendedMixed
  rw [←actual_z_div hu];ring
theorem actual_mixed_finite:
    Tendsto mixedFinite (𝓝[>] 0) (𝓝 (-20:ℝ)):=by
  have C:ContinuousAt extendedMixed 0:=by
    unfold extendedMixed f regularZ BA1 A1 B1 aD
    fun_prop (disch:=norm_num)
  have V:extendedMixed 0= -20:=by norm_num [extendedMixed,f,regularZ,BA1,A1,B1,aD]
  have L:=C.continuousWithinAt (s:=Ioi 0)
  change Tendsto extendedMixed (𝓝[>] 0) (𝓝 (extendedMixed 0)) at L
  rw [V] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with u h0 h1
  exact (actual_mixed_extension ⟨h0,h1⟩).symm

/-- q² coefficients of A.1 and A.3; the original K2 has no q².
Their actual ordinary derivative/values vanish at the boundary. -/
def Aq(u:ℝ):ℝ:=22*u^4*f u
def AqD(u:ℝ):ℝ:=88*u^3-132*u^5
def Cq(u:ℝ):ℝ:=-(-104*u^3+384*u^5-280*u^7)/(4*f u)
theorem actual_Aq_jet (u:ℝ):
    HasDerivAt (fun t=>A1 1 t-A1 0 t) (AqD u) u:=by
  have E:(fun t=>A1 1 t-A1 0 t)=Aq:=by funext t;unfold A1 Aq f;ring
  rw [E]
  have J:=((hasDerivAt_pow 4 u).fun_mul
    (AdS5CFT4.Gauge.R4Current.actual_f_jet u)).const_mul 22
  convert J using 1
  · funext t;unfold Aq;ring
  · unfold AqD f;norm_num;ring
theorem local_q_terms_zero:
    Tendsto (fun u=>Cq u-deriv (fun t=>A1 1 t-A1 0 t) u) (𝓝[>] 0) (𝓝 0):=by
  have C:ContinuousAt (fun u=>Cq u-AqD u) 0:=by unfold Cq AqD f;fun_prop (disch:=norm_num)
  have E: (fun u=>Cq u-deriv (fun t=>A1 1 t-A1 0 t) u)=(fun u=>Cq u-AqD u):=by
    funext u;rw [(actual_Aq_jet u).deriv]
  rw [E]
  have L:=C.continuousWithinAt (s:=Ioi 0)
  simpa [Cq,AqD,f] using L.tendsto

/-- A.9 static q² curvature counterterm (zeroth and first γ terms).
The zeroth order has a 1/u divergence, but no finite constant part;
the first order is regular and tends to zero. -/
def ct0(u:ℝ):ℝ:= -sqrt (f u)/u
def ct1(u:ℝ):ℝ:= -(15/2)*u*sqrt (f u)*(3*u^4-5*u^2-5)
theorem actual_ct_finite_extension {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    ct0 u+1/u=u/(1+sqrt (f u)):=by
  have F:=interior_f hu
  have S:=sq_sqrt F.le
  have N:1+sqrt (f u)≠0:=by positivity
  unfold ct0
  field_simp [N,hu.1.ne']
  unfold f at S ⊢
  nlinarith
theorem ct_has_no_finite_q:
    Tendsto (fun u=>ct0 u+1/u) (𝓝[>] 0) (𝓝 0)∧
    Tendsto ct1 (𝓝[>] 0) (𝓝 0):=by
  have C:ContinuousAt (fun u:ℝ=>u/(1+sqrt (f u))) 0:=by unfold f;fun_prop (disch:=norm_num)
  have L:=C.continuousWithinAt (s:=Ioi 0)
  have Z:Tendsto (fun u:ℝ=>u/(1+sqrt (f u))) (𝓝[>] 0) (𝓝 0):=by
    simpa [f] using L.tendsto
  refine ⟨?_,?_⟩
  · apply Z.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with u h0 h1
    exact (actual_ct_finite_extension ⟨h0,h1⟩).symm
  · have C':Continuous ct1:=by unfold ct1 f;fun_prop
    simpa [ct1,f] using (C'.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0).tendsto
#print axioms actual_leading_finite
#print axioms actual_mixed_finite
#print axioms local_q_terms_zero
#print axioms ct_has_no_finite_q
end AdS5CFT4.Gauge.R4Kappa
