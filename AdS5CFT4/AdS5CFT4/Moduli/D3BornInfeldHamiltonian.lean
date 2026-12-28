import AdS5CFT4.Moduli.D3BornInfeldLegendre
/-! Exact nonlinear electric Legendre inverse and phase-space
Hamiltonian of an Abelian D3 probe for arbitrary constant magnetic
background. The real DBI interior maps bijectively to all finite
electric displacements. The duality below is classical Hamiltonian
invariance, not a proof of interacting quantum SL(2,Z). -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld
open Real

def K(d b:Vec):ℝ:=D b*(1+sq d)-(dot d b)^2
def electricFrom(d b:Vec):Vec:=fun i=>(D b*d i-dot d b*b i)/sqrt (K d b)
def ham(d b:Vec):ℝ:=sqrt (K d b)-1

theorem K_pos(d b:Vec):0<K d b:=by
  have e:=dot_cauchy d b
  have a:=sq_nonnegative d
  have c:=Dpos b
  unfold K D at *
  nlinarith
theorem recover_dot(d b:Vec):dot (electricFrom d b) b=dot d b/sqrt (K d b):=by
  have s:0<sqrt (K d b):=sqrt_pos.mpr (K_pos d b)
  unfold electricFrom D sq dot
  field_simp [s.ne'] <;>ring

theorem recover_numerator(d b:Vec)(i:Fin 3):
    electricNumerator (electricFrom d b) b i=D b*d i/sqrt (K d b):=by
  unfold electricNumerator
  rw [recover_dot]
  unfold electricFrom
  ring

theorem recover_radicand(d b:Vec):
    radicand (electricFrom d b) b=(D b)^2/K d b:=by
  let s:=sqrt (K d b)
  have sp:0<s:=sqrt_pos.mpr (K_pos d b)
  have s2:s^2=K d b:=sq_sqrt (K_pos d b).le
  have e:dot (electricFrom d b) b=dot d b/s:=recover_dot d b
  unfold radicand
  rw [e,←s2]
  unfold electricFrom
  change D b-sq (fun i=>(D b*d i-dot d b*b i)/s)-(dot d b/s)^2=(D b)^2/s^2
  simp only [D,sq,dot] at *
  unfold K D sq dot at s2
  field_simp [sp.ne']
  linear_combination (1+b 0*b 0+b 1*b 1+b 2*b 2)*s2

theorem recover_sqrt(d b:Vec):
    sqrt (radicand (electricFrom d b) b)=D b/sqrt (K d b):=by
  rw [recover_radicand]
  apply (sqrt_eq_iff_eq_sq (div_nonneg (sq_nonneg _) (K_pos d b).le)
    (div_nonneg (Dpos b).le (sqrt_nonneg _))).mpr
  rw [div_pow,sq_sqrt (K_pos d b).le]
theorem electricFrom_real(d b:Vec):0<radicand (electricFrom d b) b:=by
  rw [recover_radicand]
  exact div_pos (sq_pos_of_pos (Dpos b)) (K_pos d b)

theorem right_inverse(d b:Vec):displacement (electricFrom d b) b=d:=by
  funext i
  unfold displacement
  rw [recover_numerator,recover_sqrt]
  field_simp [(Dpos b).ne',(sqrt_pos.mpr (K_pos d b)).ne']

theorem displacement_dot {e b:Vec}(h:0<radicand e b):
    dot (displacement e b) b=D b*dot e b/sqrt (radicand e b):=by
  let s:=sqrt (radicand e b)
  have sp:0<s:=sqrt_pos.mpr h
  unfold displacement electricNumerator
  change dot (fun i=>(e i+dot e b*b i)/s) b=D b*dot e b/s
  simp only [D,sq,dot]
  field_simp [sp.ne'];ring

theorem K_displacement {e b:Vec}(h:0<radicand e b):
    K (displacement e b) b=(D b)^2/radicand e b:=by
  let s:=sqrt (radicand e b)
  have sp:0<s:=sqrt_pos.mpr h
  have s2:s^2=radicand e b:=sq_sqrt h.le
  have sd:sq (displacement e b)=(sq e+2*(dot e b)^2+(dot e b)^2*sq b)/s^2:=by
    change sq (fun i=>(e i+dot e b*b i)/s)=_
    simp only [sq,dot]
    field_simp [sp.ne'] <;>ring
  unfold K
  rw [sd,displacement_dot h]
  change D b*(1+(sq e+2*(dot e b)^2+(dot e b)^2*sq b)/s^2)-(D b*dot e b/s)^2=(D b)^2/radicand e b
  rw [←s2]
  have ee:s^2+sq e+(dot e b)^2=D b:=by rw [s2];unfold radicand;ring
  calc
    _=D b*(s^2+sq e+(dot e b)^2)/s^2:=by unfold D;field_simp [sp.ne'] <;>ring
    _=D b^2/s^2:=by rw [ee];ring

theorem sqrt_K_displacement {e b:Vec}(h:0<radicand e b):
    sqrt (K (displacement e b) b)=D b/sqrt (radicand e b):=by
  rw [K_displacement h]
  apply (sqrt_eq_iff_eq_sq (div_nonneg (sq_nonneg _) h.le) (div_nonneg (Dpos b).le (sqrt_nonneg _))).mpr
  rw [div_pow,sq_sqrt h.le]
theorem left_inverse {e b:Vec}(h:0<radicand e b):electricFrom (displacement e b) b=e:=by
  funext i
  unfold electricFrom
  rw [displacement_dot h,sqrt_K_displacement h]
  unfold displacement electricNumerator
  field_simp [(Dpos b).ne',(sqrt_pos.mpr h).ne'] <;>ring

theorem real_legendre_bijection(b:Vec):
    ∀d:Vec,∃!e:Vec,0<radicand e b∧displacement e b=d:=by
  intro d
  refine ⟨electricFrom d b,⟨electricFrom_real d b,right_inverse d b⟩,?_⟩
  intro e h
  rw [←h.2,left_inverse h.1]

theorem actual_legendre_energy {e b:Vec}(h:0<radicand e b):
    dot (displacement e b) e-lagrangian e b=ham (displacement e b) b:=by
  let s:=sqrt (radicand e b)
  have sp:0<s:=sqrt_pos.mpr h
  have ss:s^2=radicand e b:=sq_sqrt h.le
  unfold ham lagrangian
  rw [sqrt_K_displacement h]
  unfold displacement electricNumerator
  change dot (fun i=>(e i+dot e b*b i)/s) e-(1-s)=D b/s-1
  simp only [D,sq,dot] at *
  unfold radicand D sq dot at ss
  field_simp [sp.ne']
  linear_combination ss
#print axioms real_legendre_bijection
#print axioms actual_legendre_energy
end AdS5CFT4.Moduli.D3BornInfeld
