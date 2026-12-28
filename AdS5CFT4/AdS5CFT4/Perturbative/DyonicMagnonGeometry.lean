import AdS5CFT4.Perturbative.DyonicMagnonWorldsheet

/-! # Virasoro constraints and two independent rotation-current densities

Both complex planes embed into the actual six Cartesian coordinates of
the D3 sphere. A time-dependent SO(2)×SO(2) frame avoids dropping a
derivative of the second-plane phase. All formulas below are identities
of derivatives of the explicitly embedded string. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Dyonic
open Real Penrose CircularString
open scoped BigOperators
set_option linter.unusedSimpArgs false

def eaxis : Four:=![0,0,0,1]
def point (k : Motion) (t σ : ℝ) (i : Fin 4):=obs k (aaxis i) (baxis i) (daxis i) (eaxis i) t σ
def vel (k : Motion) (j l m t σ : ℝ) (i : Fin 4):=obsV k (aaxis i) (baxis i) (daxis i) (eaxis i) j l m t σ
def rot4 (t y a b d e : ℝ) : Four:=![cos t*a-sin t*b,sin t*a+cos t*b,cos y*d-sin y*e,sin y*d+cos y*e]
def wedge (i j : Fin 4) (X Y : Four):=X i*Y j-X j*Y i

theorem point_frame (k : Motion) (t σ : ℝ) : point k t σ=
    rot4 t (V k t σ) k.c (k.s*w (U k t σ)) (k.s*h (U k t σ)) 0:=by
  funext i;fin_cases i <;>simp [point,obs,osc,x,A,B,aaxis,baxis,daxis,eaxis,rot4] <;>ring

theorem vel_frame (k : Motion) (j l m t σ : ℝ) :
    let u:=U k t σ
    vel k j l m t σ=rot4 t (V k t σ) (-j*k.s*w u) (j*k.c+k.s*m*h u^2) (-k.s*m*h u*w u) (k.s*l*h u):=by
  dsimp only;funext i;fin_cases i <;>simp [vel,obsV,oscV,v,A,B,aaxis,baxis,daxis,eaxis,rot4] <;>ring

theorem dot_rot (t y a b c d A B C D : ℝ) :
    d4 (rot4 t y a b c d) (rot4 t y A B C D)=a*A+b*B+c*C+d*D ∧
    wedge 0 1 (rot4 t y a b c d) (rot4 t y A B C D)=a*B-b*A ∧
    wedge 2 3 (rot4 t y a b c d) (rot4 t y A B C D)=c*D-d*C:=by
  simp [d4,Fin.sum_univ_four,rot4,wedge];refine ⟨?_,?_,?_⟩
  · linear_combination (a*A+b*B)*Real.sin_sq_add_cos_sq t+(c*C+d*D)*Real.sin_sq_add_cos_sq y
  · linear_combination (a*B-b*A)*Real.sin_sq_add_cos_sq t
  · linear_combination (c*D-d*C)*Real.sin_sq_add_cos_sq y

theorem vel_dot (k : Motion) (j l m J L M t σ : ℝ) :
    let u:=U k t σ
    d4 (vel k j l m t σ) (vel k J L M t σ)=j*J*(k.c^2+k.s^2*w u^2)+
      k.c*k.s*(j*M+J*m)*h u^2+k.s^2*h u^2*(m*M+l*L):=by
  dsimp only;rw [vel_frame,vel_frame,(dot_rot _ _ _ _ _ _ _ _ _ _).1]
  linear_combination k.s^2*m*M*h (U k t σ)^2*(hw_unit (U k t σ))

theorem metric_spin (k : Motion) (t σ : ℝ) :
    let X:=point k t σ;let Y:=vel k 1 (vt k) (ut k) t σ;let Z:=vel k 0 (vs k) (us k) t σ;let u:=U k t σ
    d4 X X=1 ∧ d4 Z Z=k.r^2*h u^2 ∧ d4 Y Y=1-k.r^2*h u^2 ∧ d4 Y Z=0 ∧
    wedge 0 1 X Y=1-width k*h u^2 ∧ wedge 2 3 X Y=k.s^2*vt k*h u^2:=by
  dsimp only;let u:=U k t σ
  have R : k.c^2+k.s^2*w u^2=1-k.s^2*h u^2:=by linear_combination k.angle+k.s^2*hw_unit u
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [point_frame,(dot_rot _ _ _ _ _ _ _ _ _ _).1];linear_combination k.angle+k.s^2*hw_unit u
  · rw [vel_dot]
    linear_combination h u^2*spatial k
  · rw [vel_dot];linear_combination R+h u^2*temporal k
  · rw [vel_dot];linear_combination h u^2*mixed k
  · rw [point_frame,vel_frame,(dot_rot _ _ _ _ _ _ _ _ _ _).2.1]
    linear_combination R - h u^2*width_eq k
  · rw [point_frame,vel_frame,(dot_rot _ _ _ _ _ _ _ _ _ _).2.2];ring

theorem induced (k : Motion) (t σ : ℝ) :
    let X:=sixEucl 0 0 (point k t σ)
    let Y:=sixEucl 0 0 (fun i=>deriv (fun u=>point k u σ i) t)
    let Z:=sixEucl 0 0 (fun i=>deriv (fun u=>point k t u i) σ)
    inner ℝ X X=1 ∧ inner ℝ Y Z=0 ∧
    amb (centerV 1 t 1) (centerV 1 t 1)+inner ℝ Y Y+inner ℝ Z Z=0 ∧
    ∀i,deriv (deriv (fun z=>point k z σ i)) t-deriv (deriv (fun z=>point k t z i)) σ=
      -(inner ℝ Y Y-inner ℝ Z Z)*point k t σ i:=by
  have T : (fun i=>deriv (fun u=>point k u σ i) t)=vel k 1 (vt k) (ut k) t σ:=
    funext fun i=>(jets k (aaxis i) (baxis i) (daxis i) (eaxis i) t σ).1.deriv
  have S : (fun i=>deriv (fun u=>point k t u i) σ)=vel k 0 (vs k) (us k) t σ:=
    funext fun i=>(jets k (aaxis i) (baxis i) (daxis i) (eaxis i) t σ).2.1.deriv
  obtain ⟨N,Z,Y,M,_,_⟩:=metric_spin k t σ
  simp only [sixEucl_pair,zero_mul,zero_add,T,S,N,Z,Y,M,center_induced,one_pow,one_mul]
  refine ⟨trivial,trivial,by ring,?_⟩;intro i
  rw [show 1-k.r^2*h (U k t σ)^2-k.r^2*h (U k t σ)^2=1-2*k.r^2*h (U k t σ)^2 by ring]
  exact wave k _ _ _ _ _ _
end AdS5CFT4.Perturbative.GiantMagnon.Dyonic
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Dyonic.induced
