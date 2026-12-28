import AdS5CFT4.Gauge.ROpticalSeriesEquation
import AdS5CFT4.Gauge.ROpticalFlux

/-! # Actual generic ingoing homogeneous optical field on the whole real exterior
Away from the explicit parameter resonances a single absolutely convergent
horizon series solves the original EF Maxwell equation at every finite
radius. Its boundary source is the Gamma ratio, obtained as the radial
limit of the very same solution rather than postulated as a Green function. -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics.Source
open Complex Filter Set AdS5CFT4.Moduli.Black
open scoped Topology

def aOpt (w:ℂ):=(1-I)*w/2
def bOpt (w:ℂ):=(-1-I)*w/2
def lam (w:ℂ):= -2*I*w
def admissible (w:ℂ):Prop:=clear (1+aOpt w) ∧ clear (1+bOpt w) ∧ clear (1+aOpt w+bOpt w)
def y (x:ℝ):ℝ:=(1-x^2)/(1+x^2)
private theorem yr (x:ℝ):(y x:ℂ)=1-zc x:=by
  unfold y zc;push_cast;have d:1+(x:ℂ)^2≠0:=by exact_mod_cast (show 1+x^2≠0 by positivity)
  field_simp [d];ring
private theorem yd (x:ℝ):HasDerivAt (fun t:ℝ=>(y t:ℂ)) (-zd x) x:=by
  have eq:(fun t:ℝ=>(y t:ℂ))=fun t:ℝ=>1-zc t:=funext yr
  rw [eq];apply ((hasDerivAt_const x (1:ℂ)).sub (z_der x).1).congr_deriv;ring
private theorem yinside {x:ℝ} (p:0<x):‖(y x:ℂ)‖<1:=by
  rw [norm_real,Real.norm_eq_abs,abs_lt];unfold y;constructor
  · rw [lt_div_iff₀ (by positivity:0<1+x^2)];nlinarith
  · rw [div_lt_iff₀ (by positivity:0<1+x^2)];nlinarith [sq_pos_of_pos p]
private theorem wsum (w:ℂ):lam w=2*(aOpt w+bOpt w):=by unfold lam aOpt bOpt;ring
private theorem wquad (w:ℂ):(aOpt w)^2+(bOpt w)^2=0:=by unfold aOpt bOpt;ring_nf;simp [I_sq]

def raw1 (l x F D:ℂ):=v l x*F-zd x*D
def raw2 (l x F D E:ℂ):=(v l x^2+vd l x)*F-(2*v l x*zd x+zdd x)*D+zd x^2*E
def hf (w:ℂ) (x:ℝ):=wave (term (aOpt w) (bOpt w)) (y x)
def hd (w:ℂ) (x:ℝ):=wave (derivC (term (aOpt w) (bOpt w))) (y x)
def hdd (w:ℂ) (x:ℝ):=wave (derivC (derivC (term (aOpt w) (bOpt w)))) (y x)
def field (w:ℂ) (x:ℝ):=efactor (lam w) x*hf w x
def field1 (w:ℂ) (x:ℝ):=efactor (lam w) x*raw1 (lam w) x (hf w x) (hd w x)
def field2 (w:ℂ) (x:ℝ):=efactor (lam w) x*raw2 (lam w) x (hf w x) (hd w x) (hdd w x)

private theorem swap {x:ℂ} (n1:1+x≠0) (n2:1+x^2≠0) (a b F D E:ℂ):
    let l:=2*(a+b);let u:=1-zc x
    ode l x F (raw1 l x F D) (raw2 l x F D E)=8*x/(1+x^2)*
      (u*(1-u)*E+(1+a+b)*(1-u)*D-a*b*F)-4*x/(1+x^2)*(a^2+b^2)*F:=by
  dsimp only;unfold ode raw1 raw2 zd zdd v vd zc;field_simp [n1,n2];ring

theorem all_jet {w:ℂ} (h:admissible w) {x:ℝ} (px:0<x):
    HasDerivAt (field w) (field1 w x) x ∧ HasDerivAt (field1 w) (field2 w x) x ∧
      ode (lam w) x (field w x) (field1 w x) (field2 w x)=0:=by
  let a:=aOpt w;let b:=bOpt w;let l:=lam w
  obtain ⟨A,B,C⟩:=original_gauss h.1 h.2.1 h.2.2 (yinside px)
  have Q:HasDerivAt (hf w) (hd w x*(-zd x)) x:=A.comp (h:=fun t:ℝ=>(y t:ℂ)) x (yd x)
  have D:HasDerivAt (hd w) (hdd w x*(-zd x)) x:=B.comp (h:=fun t:ℝ=>(y t:ℂ)) x (yd x)
  have V:=v_der l px.le;have Z:=(z_der x).2;have exp:=exp_der l px.le
  refine ⟨?_,?_,?_⟩
  · apply (exp.mul Q).congr_deriv;unfold field1 raw1;change _=efactor l x*(v l x*hf w x-zd x*hd w x);ring
  · apply (exp.mul ((V.mul Q).sub (Z.mul D))).congr_deriv
    unfold field2 raw2;simp only [Pi.mul_apply,Pi.sub_apply];change _=efactor l x*((v l x^2+vd l x)*hf w x-(2*v l x*zd x+zdd x)*hd w x+zd x^2*hdd w x);ring
  · let F:=hf w x;let d:=hd w x;let e:=hdd w x
    have n1:1+(x:ℂ)≠0:=by exact_mod_cast (show 1+x≠0 by linarith)
    have n2:1+(x:ℂ)^2≠0:=by exact_mod_cast (show 1+x^2≠0 by positivity)
    change (y x:ℂ)*(1-(y x:ℂ))*e+(1+a+b)*(1-(y x:ℂ))*d-a*b*F=0 at C
    have T:=swap n1 n2 a b F d e
    change ode (2*(a+b)) x F (raw1 (2*(a+b)) x F d) (raw2 (2*(a+b)) x F d e)=_ at T
    rw [←yr,C,wquad,mul_zero,mul_zero,zero_mul,sub_zero] at T
    rw [←wsum] at T
    change ode l x (efactor l x*F) (efactor l x*raw1 l x F d) (efactor l x*raw2 l x F d e)=0
    unfold ode at T ⊢;change _+_+l*F=0 at T;linear_combination efactor l x*T

theorem full_Maxwell {L H g2:ℝ} (hL:0<L) (hH:0<H) (hg:0<g2) {w:ℂ} (hw:admissible w) {r:ℝ} (hr:0<r):
    HasDerivAt (opticalJ L H g2 (lam w) (field w))
      (RDiff.sDim L H (lam w)*canonical L H g2 (lam w) (field w) r .v (.x 0)) r:=by
  have G:=all_jet hw (div_pos hH hr)
  exact original_equation hL hH hg hr (D:=field2 w) (fun _ h=>(all_jet hw h).1) G.2.1 G.2.2

theorem endpoints {w:ℂ} (hw:admissible w):
    field w 1=efactor (lam w) 1 ∧
    Tendsto (field w) (𝓝[>] 0) (𝓝 (connection (aOpt w) (bOpt w))):=by
  constructor
  · have standard (c:ℕ→ℂ):wave c 0=c 0:=by unfold wave;rw [tsum_eq_single 0 (by intro n hn;rw [zero_pow hn,mul_zero]),pow_zero,mul_one]
    simp [field,hf,y,standard,term,rise]
  · have yc:ContinuousAt y 0:=by unfold y;fun_prop (disch:=norm_num)
    have Y:Tendsto y (𝓝[>] 0) (𝓝[<] 1):=by
      apply tendsto_nhdsWithin_iff.mpr;constructor
      · have q:=yc.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto;simpa [y] using q
      · filter_upwards [self_mem_nhdsWithin] with t ht;exact (abs_lt.mp (by simpa only [norm_real,Real.norm_eq_abs] using yinside ht)).2
    have s:Tendsto (hf w) (𝓝[>] 0) (𝓝 (connection (aOpt w) (bOpt w))):=(actual_source hw.1 hw.2.1 hw.2.2).comp Y
    have E:=(exp_der (lam w) (by norm_num:0≤(0:ℝ))).continuousAt.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
    have e0:efactor (lam w) 0=1:=by simp [efactor,RCurrent.dcB]
    unfold field;simpa only [e0,one_mul] using E.mul s
#print axioms full_Maxwell
#print axioms endpoints
end AdS5CFT4.Gauge.ROptics.Source
