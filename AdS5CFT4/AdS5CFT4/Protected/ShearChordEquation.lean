import AdS5CFT4.Protected.ShearChordGeometry
/-! # Original linearized Einstein shear equation away from the point source
The two unsmeared transverse coordinates have not been set to zero. Each
second derivative acts on the actual chord kernel; the final statement uses
the actual anisotropy of the previously computed Einstein Ricci tensor. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ShearChord
open Real Filter Set AdS5CFT4.Gauge.ShearGeometry
open scoped Topology
private lemma product2 (k:ℝ) (f:ℝ→ℝ) (x:ℝ):
    deriv (deriv (fun y=>k*f y)) x=k*deriv (deriv f) x:=by rw [deriv_const_mul_field',deriv_const_mul_field]
theorem kernel_einstein {z r t u:ℝ} (hz:0<z) (hr:0<r) (away:0<(z-r)^2+t^2+u^2):
    deriv (deriv (fun w=>K w r t u)) z - (3/z)*deriv (fun w=>K w r t u) z+
    deriv (deriv (fun w=>K z r w u)) t+deriv (deriv (fun w=>K z r t w)) u=0:=by
  have ch:=chord_pos hz hr away
  have dz:=path_jet (f:=fun w=>chord w r t u) (v:=fun w=>Z₁ w r t u) ch ((lt_mem_nhds hz).mono (fun x hx=>zderiv hx hr t u)) (zsecond hz hr t u) 0 1
  have hv (a b:ℝ) (ah:1<chord z r a b):=
    path_jet (f:=fun w=>chord z r w b) (v:=fun w=>X₁ z r w) ah (.of_forall (fun x=>xderiv hz hr x b)) (xsecond z r a) z 0
  have T:=hv t u ch
  have Us:=hv u t (by simpa only [symmetry z r u t] using ch)
  have E (x:ℝ):chord z r x t=chord z r t x:=symmetry .. 
  simp_rw [E] at Us
  simp only [zero_add,one_mul,mul_zero,add_zero,zero_mul] at dz T Us
  have H:=homogeneous ch
  calc _=(r/(4*π*z))*((chord z r t u^2-1)*F₂ (chord z r t u)+3*chord z r t u*F₁ (chord z r t u)-3*F (chord z r t u)):=by
          unfold K;rw [product2 (r/(4*π)) (fun w=>w*F (chord w r t u)) z,
             product2 (r/(4*π)) (fun w=>z*F (chord z r w u)) t,
             product2 (r/(4*π)) (fun w=>z*F (chord z r t w)) u,deriv_const_mul_field,dz.1,dz.2,T.2,Us.2,←chord_gradient hz hr,←chord_hessian hz hr]
          field_simp [hz.ne',pi_ne_zero] <;> ring
       _=0:=by rw [H,mul_zero]

def jet (z r t u:ℝ):Jet where
  b:=exp (K z r t u)
  w:= -1/z
  v:=1/z^2
  pt:=deriv (fun w=>K z r w u) t
  pu:=deriv (fun w=>K z r t w) u
  pz:=deriv (fun w=>K w r t u) z
  ptt:=deriv (deriv (fun w=>K z r w u)) t
  puu:=deriv (deriv (fun w=>K z r t w)) u
  pzz:=deriv (deriv (fun w=>K w r t u)) z
theorem ricci_off_source {z r t u:ℝ} (hz:0<z) (hr:0<r) (away:0<(z-r)^2+t^2+u^2):
    ric (jet z r t u) 1=ric (jet z r t u) 2:=by
  apply sub_eq_zero.mp;rw [anisotropic_einstein _ (exp_pos _) hz rfl];dsimp only [jet]
  linarith only [kernel_einstein hz hr away]
end AdS5CFT4.Protected.Witten.ShearChord
#print axioms AdS5CFT4.Protected.Witten.ShearChord.ricci_off_source
