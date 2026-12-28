import AdS5CFT4.Protected.ContactParameters
noncomputable section
namespace AdS5CFT4.Protected.GlobalHeavyLightOrbital
open Real MeasureTheory Set Filter AdS5CFT4.Protected.Witten.Contact
open scoped Interval Topology

def black (u t:ℝ):ℝ:=1+t-u/t
def radP (u t:ℝ):ℝ:=2*t^2*black u t
def timeW (u t:ℝ):ℝ:=t/(2*black u t)
def massU (l d t:ℝ):ℝ:=(t*d*(d-4)+l*(l+2))/2
/-- Original global KG density with t=r², including its actual radial Jacobian. -/
theorem actual_chart (u l d r:ℝ)(hr:0<r)(hf:black u (r^2)≠0):
 r^3*black u (r^2)*(2*r)^2/(2*r)=radP u (r^2) ∧
 r^3/black u (r^2)/(2*r)=timeW u (r^2) ∧
 r^3*(d*(d-4)+l*(l+2)/r^2)/(2*r)=massU l d (r^2):=by
 unfold radP timeW massU
 constructor
 · field_simp [hr.ne'] <;> ring
 · constructor <;> field_simp [hr.ne',hf] <;> ring

theorem actual_source_jets (t:ℝ)(ht:0<t):
 HasDerivAt (fun u=>radP u t) (-2*t) 0 ∧ HasDerivAt (fun u=>timeW u t) (1/(2*(1+t)^2)) 0 := by
 have F:HasDerivAt (fun u:ℝ=>1+t-u/t) (-1/t) 0 := by
  convert (hasDerivAt_const (0:ℝ) (1+t)).sub ((hasDerivAt_id (0:ℝ)).div_const t) using 1
  · rfl
  · ring
 have H:0<1+t:=by positivity
 constructor
 · have J:=F.const_mul (2*t^2)
   convert J using 1
   · rfl
   · field_simp [ht.ne'] <;> ring
 · have F2 : HasDerivAt (fun u:ℝ=>2*(1+t-u/t)) (2*(-1/t)) 0 := F.const_mul 2
   have J:= (hasDerivAt_const (0:ℝ) t).div F2 (by norm_num;positivity)
   convert J using 1
   · rfl
   · simp only [zero_div,sub_zero,zero_mul,zero_sub]
     field_simp [ht.ne',H.ne'] <;> ring

def mode(l d t:ℝ):ℝ:=t^(l/2)*(1+t)^(-(l+d)/2)
def logJet(l d t:ℝ):ℝ:=l/(2*t)-(l+d)/(2*(1+t))
lemma actual_mode_jet(l d t:ℝ)(ht:0<t):HasDerivAt (mode l d) (mode l d t*logJet l d t) t:=by
 have h:0<1+t:=by positivity
 have A:=Real.hasDerivAt_rpow_const (p:=l/2) (Or.inl ht.ne')
 have B:HasDerivAt (fun x:ℝ=>1+x) 1 t:=by simpa [add_comm] using (hasDerivAt_id t).const_add 1
 have E:=A.mul ((Real.hasDerivAt_rpow_const (p:=-(l+d)/2) (Or.inl h.ne')).comp t B)
 convert E using 1
 · rfl
 · simp only [mode,logJet,Function.comp_apply,mul_one,rpow_sub_one ht.ne',rpow_sub_one h.ne'];field_simp [ht.ne',h.ne'] <;> ring
lemma mode_square(l d t:ℝ)(ht:0<t):(mode l d t)^2=t^l*(1+t)^(-(l+d)):=by
 have h:0<1+t:=by positivity
 unfold mode
 rw [pow_two,mul_mul_mul_comm,←rpow_add ht,←rpow_add h]
 congr 2 <;> ring

def flux(l d t:ℝ):ℝ:=t*(l-d*t)*mode l d t
lemma original_flux(l d t:ℝ)(ht:0<t):radP 0 t*deriv (mode l d) t=flux l d t:=by
 rw [(actual_mode_jet l d t ht).deriv];unfold radP black flux logJet
 field_simp [ht.ne',show 1+t≠0 by positivity] <;> ring

theorem actual_ground(l d t:ℝ)(ht:0<t):
 -deriv (fun z=>radP 0 z*deriv (mode l d) z) t+massU l d t*mode l d t=(l+d)^2*timeW 0 t*mode l d t:=by
 have E:(fun z=>radP 0 z*deriv (mode l d) z)=ᶠ[𝓝 t] flux l d:=by
  filter_upwards [Ioi_mem_nhds ht] with z hz;exact original_flux l d z hz
 have A:HasDerivAt (fun z:ℝ=>z*(l-d*z)) (l-2*d*t) t:=by
  convert (hasDerivAt_id t).mul ((hasDerivAt_const t l).sub ((hasDerivAt_id t).const_mul d)) using 1
  · rfl
  · simp only [id_eq,Pi.sub_apply];ring
 have F:=A.mul (actual_mode_jet l d t ht)
 rw [E.deriv_eq,show deriv (flux l d) t=_ from F.deriv]
 unfold logJet massU timeW black
 simp only [zero_div,sub_zero]
 field_simp [ht.ne',show 1+t≠0 by positivity] <;> ring

/-- True first-order fixed-mode Rayleigh numerator, with both original jets retained. -/
def numDensity(l d t:ℝ):ℝ:=2*t*(deriv (mode l d) t)^2+(l+d)^2/(2*(1+t)^2)*(mode l d t)^2
lemma ray_left(l d t:ℝ)(ht:0<t):ray l (d+1) t=(mode l d t)^2/(t*(1+t)):=by
 have h:0<1+t:=by positivity
 rw [mode_square l d t ht];unfold ray
 rw [show -(l+(d+1))=-(l+d)-1 by ring,rpow_sub_one ht.ne',rpow_sub_one h.ne'];field_simp [ht.ne',h.ne'] <;> ring
lemma ray_middle(l d t:ℝ)(ht:0<t):ray (l+1) d t=(mode l d t)^2/(1+t):=by
 have h:0<1+t:=by positivity
 rw [mode_square l d t ht];unfold ray
 rw [show l+1-1=l by ring,show -((l+1)+d)=-(l+d)-1 by ring,rpow_sub_one h.ne'];ring
lemma ray_right(l d t:ℝ)(ht:0<t):ray (l+2) (d-1) t=t*(mode l d t)^2/(1+t):=by
 have h:0<1+t:=by positivity
 rw [mode_square l d t ht];unfold ray
 rw [show l+2-1=l+1 by ring,show -((l+2)+(d-1))=-(l+d)-1 by ring,rpow_add_one ht.ne',rpow_sub_one h.ne'];ring

theorem actual_densities(l d t:ℝ)(ht:0<t):
 numDensity l d t=l^2/2*ray l (d+1) t+d^2/2*ray (l+1) d t ∧
 timeW 0 t*(mode l d t)^2=ray (l+2) (d-1) t/2:=by
 constructor
 · rw [numDensity,(actual_mode_jet l d t ht).deriv,ray_left l d t ht,ray_middle l d t ht]
   unfold logJet;field_simp [ht.ne',show 1+t≠0 by positivity] <;> ring
 · rw [ray_right l d t ht];unfold timeW black;field_simp [ht.ne',show 1+t≠0 by positivity] <;> ring

lemma ray_L1(a b:ℝ)(ha:1≤a)(hb:1≤b):IntegrableOn (ray a b) (Ioi 0):=by
 have I:IntervalIntegrable (fun x:ℝ=>x^(a-1)*(1-x)^(b-1)) volume 0 1:=by
  apply Continuous.intervalIntegrable
  have A:0≤a-1:=by linarith
  have B:0≤b-1:=by linarith
  fun_prop (disch:=assumption)
 have J:IntegrableOn (fun x:ℝ=>x^(a-1)*(1-x)^(b-1)) (Ioo (0:ℝ) 1):=((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num: (0:ℝ)≤1)).1 I).mono_set Ioo_subset_Ioc_self
 have C:=integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo (fun x hx=>(toRay_deriv hx).hasDerivWithinAt) toRay_inj (ray a b)
 rw [toRay_image] at C
 apply C.2
 have H:EqOn (fun x=>abs (1/(1-x)^2) • ray a b (toRay x)) (fun x=>x^(a-1)*(1-x)^(b-1)) (Ioo (0:ℝ) 1):=by
  intro x hx;dsimp only;rw [smul_eq_mul,abs_of_nonneg (by positivity),euler_pull a b hx]
 rw [integrableOn_congr_fun H measurableSet_Ioo];exact J

def numerator(l d:ℝ):ℝ:=∫t in Ioi (0:ℝ),numDensity l d t
def denominator(l d:ℝ):ℝ:=∫t in Ioi (0:ℝ),timeW 0 t*(mode l d t)^2
lemma measured_num(l d:ℝ)(hl:1≤l)(hd:2≤d):numerator l d=l^2/2*beta l (d+1)+d^2/2*beta (l+1) d:=by
 unfold numerator
 calc _=∫t in Ioi (0:ℝ),l^2/2*ray l (d+1) t+d^2/2*ray (l+1) d t:=by
        apply setIntegral_congr_fun measurableSet_Ioi;intro t h;exact (actual_densities l d t h).1
      _=_:=by
        rw [integral_add ((ray_L1 l (d+1) hl (by linarith)).const_mul _) ((ray_L1 (l+1) d (by linarith) (by linarith)).const_mul _),integral_const_mul,integral_const_mul]
        rw [beta_ray (by linarith:0<l) (by linarith:0<d+1),beta_ray (by linarith:0<l+1) (by linarith:0<d)]
lemma measured_den(l d:ℝ)(hl:1≤l)(hd:2≤d):denominator l d=beta (l+2) (d-1)/2:=by
 unfold denominator
 calc _=∫t in Ioi (0:ℝ),(1/2)*ray (l+2) (d-1) t:=by
        apply setIntegral_congr_fun measurableSet_Ioi;intro t h;dsimp only;rw [(actual_densities l d t h).2];ring
      _=_:=by rw [integral_const_mul,beta_ray (by linarith:0<l+2) (by linarith:0<d-1)];ring

def shift(u l d:ℝ):ℝ:= -u*numerator l d/(2*(l+d)*denominator l d)
theorem actual_shift(u l d:ℝ)(hl:1≤l)(hd:2≤d):shift u l d= -u*d*(d-1)/(2*(l+1)):=by
 have A:0<l:=by linarith
 have B:0<d-1:=by linarith
 have C:0<l+d:=by linarith
 have G:Gamma d=(d-1)*Gamma (d-1):=by convert Gamma_add_one B.ne' using 1 <;> congr 1 <;> ring
 rw [shift,measured_num l d hl hd,measured_den l d hl hd];unfold beta
 rw [show l+(d+1)=l+d+1 by ring,show l+1+d=l+d+1 by ring,show l+2+(d-1)=l+d+1 by ring,
   show l+2=l+1+1 by ring,Gamma_add_one C.ne',Gamma_add_one (by positivity: l+1≠0),Gamma_add_one A.ne',Gamma_add_one (by linarith:d≠0),G]
 field_simp [A.ne',B.ne',C.ne',show l+1≠0 by positivity,(Gamma_pos_of_pos A).ne',(Gamma_pos_of_pos B).ne',(Gamma_pos_of_pos C).ne'] <;> ring

theorem physical_D3(l d H N:ℝ)(hl:1≤l)(hd:2≤d):
 shift (4*H/(3*N^2)) l d= -2*H*d*(d-1)/(3*N^2*(l+1)):=by
 rw [actual_shift _ l d hl hd]
 by_cases E:N=0
 · simp [E]
 · field_simp [E,show l+1≠0 by positivity] <;> ring
#print axioms actual_chart
#print axioms actual_source_jets
#print axioms actual_ground
#print axioms actual_densities
#print axioms measured_num
#print axioms measured_den
#print axioms actual_shift
#print axioms physical_D3
end AdS5CFT4.Protected.GlobalHeavyLightOrbital
