import AdS5CFT4.Perturbative.CircularSUFrame
import AdS5CFT4.Perturbative.StringTransportODE
import Mathlib.Analysis.Normed.Operator.Mul
/-! # Reconstructed rotating-frame transport of the actual circular D3 string.
The connection is built from its original two Maurer derivatives. The
constant generator comes from differentiating the rotating frame, not from
a spectral ansatz. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CircularCurve
open Matrix Complex MagnonRep CircularString StringLax.Ordered Set Real
open scoped BigOperators Topology Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
def mag (ω m z:ℝ):ℝ:=Real.sqrt (ω^2+(m*z)^2)
def step (z:ℝ):ℝ:=z/(1-z^2)
def quasi (ω m z:ℝ):ℝ:=2*π*step z*mag ω m z
def Lspace (ω m z t s:ℝ):Mat:=(1-z^2)⁻¹ •
  (invString ω m t s*coord (V ω m t s 0 1)+z • (invString ω m t s*coord (V ω m t s 1 0)))
def reduced (ω m z:ℝ):Mat:=gen (m*z) ω
theorem reduced_square (ω m z:ℝ):reduced ω m z*reduced ω m z=-(mag ω m z)^2 • (1:Mat):=by
  have H:mag ω m z^2=ω^2+(m*z)^2:=Real.sq_sqrt (by positivity)
  ext i j;fin_cases i <;>fin_cases j <;>simp [reduced,gen,Matrix.mul_fin_two,Matrix.one_apply,Complex.real_smul,H] <;>
    push_cast <;>ring_nf <;>simp [Complex.I_sq] <;>ring
theorem connection (ω m z t s:ℝ):Lspace ω m z t s=
    rot (-(m*s))*((1-z^2)⁻¹ • gen m (z*ω))*rot (m*s):=by
  unfold Lspace
  rw [maurer,maurer];try simp only [mul_zero,mul_one,zero_mul,zero_add,add_zero]
  have E:gen m 0+z • gen 0 ω=gen m (z*ω):=by
    ext i j;fin_cases i <;>fin_cases j <;>simp [gen,Complex.real_smul] <;>ring
  calc _=(1-z^2)⁻¹ • (rot (-(m*s))*(gen m 0+z • gen 0 ω)*rot (m*s)):=by
         simp [Matrix.mul_add,Matrix.add_mul,mul_smul_comm,smul_mul_assoc]
       _=_:=by rw [E,mul_smul_comm,smul_mul_assoc]
def exponent (ω m z s:ℝ):Mat:=(Real.cos (step z*mag ω m z*s)) • (1:Mat)-
    (Real.sin (step z*mag ω m z*s)/mag ω m z) • reduced ω m z
def path (ω m z s:ℝ):Mat:=rot (-(m*s))*exponent ω m z s
def field (ω m z:ℝ):ℝ→Op Mat:=fun s=>-(ContinuousLinearMap.mul ℝ Mat (Lspace ω m z 0 s))
theorem exponent_der (ω m z s:ℝ) (N:mag ω m z≠0):
    HasDerivAt (exponent ω m z) ((-(step z)) • (reduced ω m z*exponent ω m z s)) s:=by
  let η:=mag ω m z
  let v:=step z
  have D:=((hasDerivAt_id' s).const_mul (v*η))
  have H:=((D.cos.smul_const (1:Mat)).sub ((D.sin.div_const η).smul_const (reduced ω m z)))
  have J:((-(v*η)*Real.sin (v*η*s))) • (1:Mat)-
      ((v*η*Real.cos (v*η*s))/η) • reduced ω m z=
      (-v) • (reduced ω m z*exponent ω m z s):=by
    change _=(-v) • (reduced ω m z*((Real.cos (v*η*s)) • (1:Mat)-
       (Real.sin (v*η*s)/η) • reduced ω m z))
    rw [Matrix.mul_sub,mul_smul_comm,mul_smul_comm,Matrix.mul_one,reduced_square,smul_sub,smul_smul,smul_smul,smul_smul]
    have N1:(v*η*Real.cos (v*η*s))/η=v*Real.cos (v*η*s):=by field_simp [show η≠0 from N] <;>ring
    have N2:(-v)*(Real.sin (v*η*s)/η)*(-η^2)=v*η*Real.sin (v*η*s):=by field_simp [show η≠0 from N] <;>ring
    change _=((-v)*Real.cos (v*η*s)) • reduced ω m z-((-v)*(Real.sin (v*η*s)/η)*(-η^2)) • (1:Mat)
    rw [N1,N2];module
  apply H.congr_deriv
  simpa only [mul_one,mul_comm (Real.sin _),mul_comm (Real.cos _),η,v,neg_mul] using J
theorem rot_der (m s:ℝ):
    HasDerivAt (fun t=>rot (-(m*t))) (rot (-(m*s))*gen (-m) 0) s:=by
  apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
  fin_cases i <;>fin_cases j
  · simpa [rot,gen,Matrix.mul_fin_two,neg_mul,mul_comm,mul_left_comm] using phase_deriv (-m) s
  · simp [rot,gen,Matrix.mul_fin_two,hasDerivAt_const]
  · simp [rot,gen,Matrix.mul_fin_two,hasDerivAt_const]
  · simpa [rot,gen,Matrix.mul_fin_two,neg_mul,neg_neg,mul_comm,mul_left_comm] using phase_deriv m s
theorem path_ode (ω m z s:ℝ) (Z:1-z^2≠0) (N:mag ω m z≠0):
    HasDerivAt (path ω m z) (field ω m z s (path ω m z s)) s:=by
  have gScale (a b r:ℝ):(r • gen a b)=gen (r*a) (r*b):=by
    ext i j;fin_cases i <;>fin_cases j <;>simp [gen,Complex.real_smul] <;>push_cast <;>ring
  have gAdd (a b c d:ℝ):gen a b+gen c d=gen (a+c) (b+d):=by
    ext i j;fin_cases i <;>fin_cases j <;>simp [gen] <;>push_cast <;>ring
  have D1:-m+(-step z)*(m*z)=-(1-z^2)⁻¹*m:=by unfold step;field_simp[Z];ring
  have D2:0+(-step z)*ω=-(1-z^2)⁻¹*(z*ω):=by unfold step;field_simp[Z];ring
  have H:gen (-m) 0+(-step z) • reduced ω m z= -(1-z^2)⁻¹ • gen m (z*ω):=by
    unfold reduced
    simp only [←Complex.ofReal_mul,←Complex.ofReal_neg,←Complex.ofReal_zero]
    rw [gScale (m*z) ω (-step z),gScale m (z*ω) (-(1-z^2)⁻¹)]
    simp only [←Complex.ofReal_mul]
    rw [gAdd (-m) 0 ((-step z)*(m*z)) ((-step z)*ω)]
    simp only [←Complex.ofReal_add,←Complex.ofReal_mul,D1,D2]
  have C:rot (m*s)*rot (-(m*s))=1:=by rw [rot_mul,add_neg_cancel,rot_zero]
  apply ((rot_der m s).mul (exponent_der ω m z s N)).congr_deriv
  change (rot (-(m*s))*gen (-m) 0)*exponent ω m z s+
      rot (-(m*s))*((-step z) • (reduced ω m z*exponent ω m z s))= -(Lspace ω m z 0 s*path ω m z s)
  rw [connection,path]
  calc _=rot (-(m*s))*((gen (-m) 0+(-step z) • reduced ω m z)*exponent ω m z s):=by
         simp [Matrix.add_mul,Matrix.mul_add,smul_mul_assoc,Matrix.mul_assoc]
       _= -(rot (-(m*s))*((1-z^2)⁻¹ • gen m (z*ω))*exponent ω m z s):=by rw [H];simp [neg_smul,Matrix.mul_assoc]
       _=_:=congrArg Neg.neg (by
         calc rot (-(m*s))*((1-z^2)⁻¹ • gen m (z*ω))*exponent ω m z s=
              rot (-(m*s))*((1-z^2)⁻¹ • gen m (z*ω))*((rot (m*s)*rot (-(m*s)))*exponent ω m z s):=by rw [C,Matrix.one_mul]
              _=_:=by simp only [Matrix.mul_assoc])
theorem field_cont (ω m z:ℝ):Continuous (field ω m z):=by
  apply Continuous.neg;apply (ContinuousLinearMap.mul ℝ Mat).continuous.comp
  change Continuous (fun s=>Lspace ω m z 0 s)
  rw [show (fun s=>Lspace ω m z 0 s)=(fun s=>rot (-(m*s))*((1-z^2)⁻¹ • gen m (z*ω))*rot (m*s)) from funext (connection ω m z 0)]
  have R (a:ℝ):Continuous (fun s:ℝ=>rot (a*s)):=by
    apply continuous_matrix;intro i j;fin_cases i <;>fin_cases j <;>simp [rot,phase] <;>fun_prop
  have H:Continuous (fun s:ℝ=>rot (-(m*s))):=by simpa only [neg_mul] using R (-m)
  exact (H.mul continuous_const).mul (R m)
theorem actual_transport (ω m z:ℝ) (Z:1-z^2≠0) (N:mag ω m z≠0) {s:ℝ} (S:0≤s):
    T (field ω m z) (1:Mat) s=path ω m z s:=by
  have J:EqOn (path ω m z) (T (field ω m z) (1:Mat)) (Icc 0 s):=
    unique (field_cont ω m z) S (fun x _=>(path_ode ω m z x Z N).hasDerivWithinAt) (by simp [path,exponent,rot_zero])
  exact (J ⟨S,le_rfl⟩).symm
end AdS5CFT4.Perturbative.CircularCurve
#print axioms AdS5CFT4.Perturbative.CircularCurve.actual_transport
