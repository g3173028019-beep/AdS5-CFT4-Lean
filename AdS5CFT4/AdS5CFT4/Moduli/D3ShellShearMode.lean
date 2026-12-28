import AdS5CFT4.Moduli.D3ShellShearRicciOperator
/-! Actual original D3 volume-preserving worldvolume shear.
The fiber logarithms are −A±ε f on two flat directions, −A
on the third, and A+log r on the five sphere directions.
All first and selected second derivatives are actual scalar jets. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Shear
open Real Finset Filter Set
open scoped BigOperators Topology

def sg(i:Fin 8):ℝ:=if i.val<3 then -1 else 1
def ang(i:Fin 8):ℝ:=if i.val<3 then 0 else 1
def spin(i:Fin 8):ℝ:=if i=0 then 1 else if i=1 then -1 else 0
def Fdiag(A:ℝ→ℝ)(f:Field)(ε:ℝ):Fiber:=fun t r i=>
    sg i*A r+ang i*log r+ε*spin i*f t r

def ft(f:Field)(t r:ℝ):ℝ:=deriv (fun s=>f s r) t
def fr(f:Field)(t r:ℝ):ℝ:=deriv (f t) r
def ftt(f:Field)(t r:ℝ):ℝ:=deriv (fun s=>ft f s r) t
def frr(f:Field)(t r:ℝ):ℝ:=deriv (fr f t) r
def fieldReg(f:Field)(t r:ℝ):Prop:=
  DifferentiableAt ℝ (fun s=>f s r) t ∧DifferentiableAt ℝ (f t) r

theorem Ftime_jet(A:ℝ→ℝ)(f:Field)(ε t r:ℝ)(i:Fin 8)(h:fieldReg f t r):
    HasDerivAt (fun s=>Fdiag A f ε s r i) (ε*spin i*ft f t r) t:=by
  simpa [Fdiag,ft] using (h.1.hasDerivAt.const_mul (ε*spin i)).const_add
    (sg i*A r+ang i*log r)

theorem Fradial_jet(A:ℝ→ℝ)(f:Field)(ε t r:ℝ)(i:Fin 8)(rp:0<r)(h:fieldReg f t r)
    (hA:DifferentiableAt ℝ A r):
    HasDerivAt (fun s=>Fdiag A f ε t s i) (sg i*deriv A r+ang i/r+ε*spin i*fr f t r) r:=by
  have L:=((hasDerivAt_log rp.ne').const_mul (ang i))
  have J:=((hA.hasDerivAt.const_mul (sg i)).fun_add L).fun_add
    (h.2.hasDerivAt.const_mul (ε*spin i))
  apply J.congr_deriv
  unfold fr
  ring

theorem F_regular(A:ℝ→ℝ)(f:Field)(ε:ℝ)
    (hA:∀r,0 < r →DifferentiableAt ℝ A r)
    (hf:∀t r,0 < r →fieldReg f t r):
    ∀t r,0 < r → reg (Fdiag A f ε) t r:=by
  intro t r rp i
  exact ⟨(Ftime_jet A f ε t r i (hf t r rp)).differentiableAt,
    (Fradial_jet A f ε t r i rp (hf t r rp) (hA r rp)).differentiableAt⟩

theorem time_Fpart(A:ℝ→ℝ)(f:Field)(ε t r:ℝ)(i:Fin 8)(h:fieldReg f t r):
    fpart (Fdiag A f ε) 0 t r i=ε*spin i*ft f t r:=
  (Ftime_jet A f ε t r i h).deriv

theorem radial_Fpart(A:ℝ→ℝ)(f:Field)(ε t r:ℝ)(i:Fin 8)(rp:0<r)
    (h:fieldReg f t r)(hA:DifferentiableAt ℝ A r):
    fpart (Fdiag A f ε) 1 t r i=sg i*deriv A r+ang i/r+ε*spin i*fr f t r:=
  (Fradial_jet A f ε t r i rp h hA).deriv

theorem sums:(∑i:Fin 8,sg i)=2 ∧ (∑i:Fin 8,ang i)=5 ∧ (∑i:Fin 8,spin i)=0:=by
  norm_num [Fin.sum_univ_succ,sg,ang,spin]

theorem time_trace(A:ℝ→ℝ)(f:Field)(ε t r:ℝ)(h:fieldReg f t r):
    (∑i:Fin 8,fpart (Fdiag A f ε) 0 t r i)=0:=by
  simp_rw [time_Fpart A f ε t r _ h]
  rw [←Finset.sum_mul,←Finset.mul_sum,sums.2.2,mul_zero,zero_mul]

theorem radial_trace(A:ℝ→ℝ)(f:Field)(ε t r:ℝ)(rp:0<r)(h:fieldReg f t r)
    (hA:DifferentiableAt ℝ A r):
    (∑i:Fin 8,fpart (Fdiag A f ε) 1 t r i)=2*deriv A r+5/r:=by
  simp_rw [radial_Fpart A f ε t r _ rp h hA]
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,←sum_div,←sum_mul,←mul_sum,sums.1,sums.2.1,sums.2.2,mul_zero,zero_mul,add_zero]

theorem second_time_jet(A:ℝ→ℝ)(f:Field)(ε t r:ℝ)(i:Fin 8)
    (h:∀t,fieldReg f t r)(hS:DifferentiableAt ℝ (fun s=>ft f s r) t):
    HasDerivAt (fun s=>fpart (Fdiag A f ε) 0 s r i) (ε*spin i*ftt f t r) t:=by
  have E:(fun s=>fpart (Fdiag A f ε) 0 s r i)=fun s=>ε*spin i*ft f s r:=by
    funext s;rw [time_Fpart A f ε s r i (h s)]
  rw [E]
  exact hS.hasDerivAt.const_mul _

theorem second_radial_jet(A:ℝ→ℝ)(f:Field)(ε t r:ℝ)(i:Fin 8)(rp:0<r)
    (h:∀r,0 < r →fieldReg f t r)(hA:∀r,0 < r →DifferentiableAt ℝ A r)
    (hAA:DifferentiableAt ℝ (deriv A) r)(hS:DifferentiableAt ℝ (fr f t) r):
    HasDerivAt (fun s=>fpart (Fdiag A f ε) 1 t s i)
      (sg i*deriv (deriv A) r-ang i/r^2+ε*spin i*frr f t r) r:=by
  have J:HasDerivAt (fun s=>sg i*deriv A s+ang i/s+ε*spin i*fr f t s)
      (sg i*deriv (deriv A) r-ang i/r^2+ε*spin i*frr f t r) r:=by
    have L:= (hasDerivAt_const r (ang i)).div (hasDerivAt_id' r) rp.ne'
    apply (((hAA.hasDerivAt.const_mul (sg i)).fun_add L).fun_add
      (hS.hasDerivAt.const_mul (ε*spin i))).congr_deriv
    unfold frr;ring
  apply J.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds rp] with s sp
  exact radial_Fpart A f ε t s i sp (h s sp) (hA s sp)

theorem selected_time_second(A:ℝ→ℝ)(f:Field)(ε t r:ℝ)(i:Fin 8)
    (h:∀t,fieldReg f t r)(hS:DifferentiableAt ℝ (fun s=>ft f s r) t):
    second (Fdiag A f ε) 0 t r i=ε*spin i*ftt f t r:=
  (second_time_jet A f ε t r i h hS).deriv

theorem selected_radial_second(A:ℝ→ℝ)(f:Field)(ε t r:ℝ)(i:Fin 8)(rp:0<r)
    (h:∀r,0 < r →fieldReg f t r)(hA:∀r,0 < r →DifferentiableAt ℝ A r)
    (hAA:DifferentiableAt ℝ (deriv A) r)(hS:DifferentiableAt ℝ (fr f t) r):
    second (Fdiag A f ε) 1 t r i=sg i*deriv (deriv A) r-ang i/r^2+ε*spin i*frr f t r:=
  (second_radial_jet A f ε t r i rp h hA hAA hS).deriv

#print axioms F_regular
#print axioms radial_trace
#print axioms selected_radial_second
end AdS5CFT4.Moduli.UniformShell.Shear
