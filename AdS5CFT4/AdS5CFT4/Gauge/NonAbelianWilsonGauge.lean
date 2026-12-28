import AdS5CFT4.Gauge.NonAbelianWilsonTransport

/-! Gauge covariance and path concatenation of the actual ordered
transport, including arbitrary noncommuting generators. The two
endpoint matrices appear on opposite sides; this cannot in general
be replaced by the exponential of a single line integral. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonAbelianWilson
open Set Filter
open scoped Topology
variable {A:Type*}[NormedRing A][NormedAlgebra ℝ A][CompleteSpace A]

def shift (B:ℝ→A)(p:ℝ):ℝ→A:=fun s=>B (p+s)

theorem actual_concatenation {B:ℝ→A}(C:Continuous B){p R:ℝ}(hp:0≤p)(hR:0≤R)
    {s:ℝ}(hs:s∈Icc 0 R):
    U B (p+s)=U (shift B p) s*U B p:=by
  have Cp:Continuous (shift B p):=C.comp (continuous_const.add continuous_id)
  have hPR:0≤p+R:=add_nonneg hp hR
  have p0:p∈Icc 0 (p+R):=⟨hp,by linarith⟩
  have D (t:ℝ)(ht:t∈Icc 0 R):
      HasDerivWithinAt (fun t=>U B (p+t)*V B p)
        (shift B p t*(U B (p+t)*V B p)) (Icc 0 R) t:=by
    have pt:p+t∈Icc 0 (p+R):=⟨add_nonneg hp ht.1,by linarith [ht.2]⟩
    have M:MapsTo (fun t:ℝ=>p+t) (Icc 0 R) (Icc 0 (p+R)):=
      fun x hx=>⟨add_nonneg hp hx.1,by linarith [hx.2]⟩
    have H:HasDerivWithinAt (fun t=>U B (p+t)) (B (p+t)*U B (p+t)) (Icc 0 R) t:=by
      simpa [Function.comp_def] using (actual_forward C hPR pt).scomp t
        (((hasDerivAt_id' t).const_add p).hasDerivWithinAt) M
    apply (H.mul_const (V B p)).congr_deriv
    unfold shift
    noncomm_ring
  have Z:U B (p+0)*V B p=1:=by simpa using (actual_inverse C hPR p0).2
  have H:=forward_unique Cp hR Z D
  have Hs:=H hs
  have Q:=congrArg (fun x=>x*U B p) Hs
  change U B (p+s)*V B p*U B p=U (shift B p) s*U B p at Q
  rw [mul_assoc,(actual_inverse C hPR p0).1,mul_one] at Q
  exact Q

def transform (B g gi dg:ℝ→A):ℝ→A:=
  fun s=>dg s*gi s+g s*B s*gi s

theorem transformed_cont {B g gi dg:ℝ→A}(CB:Continuous B)(Cg:Continuous g)
    (Ci:Continuous gi)(Cd:Continuous dg):Continuous (transform B g gi dg):=by
  unfold transform
  exact (Cd.mul Ci).add ((Cg.mul CB).mul Ci)

theorem actual_finite_covariance {B g gi dg:ℝ→A}(CB:Continuous B)(Cg:Continuous g)
    (Ci:Continuous gi)(Cd:Continuous dg)(Dg:∀s,HasDerivAt g (dg s) s)
    {R:ℝ}(hR:0≤R)
    (I:∀s∈Icc 0 R,g s*gi s=1 ∧ gi s*g s=1){s:ℝ}(hs:s∈Icc 0 R):
    U (transform B g gi dg) s=g s*U B s*gi 0:=by
  have D (t:ℝ)(ht:t∈Icc 0 R):
      HasDerivWithinAt (fun t=>g t*U B t*gi 0)
        (transform B g gi dg t*(g t*U B t*gi 0)) (Icc 0 R) t:=by
    apply (((Dg t).hasDerivWithinAt.mul (actual_forward CB hR ht)).mul_const (gi 0)).congr_deriv
    unfold transform
    have X:gi t*g t=1:=(I t ht).2
    calc
      _=(dg t*U B t+g t*(B t*U B t))*gi 0:=by rfl
      _=(dg t*(gi t*g t)*U B t+g t*B t*(gi t*g t)*U B t)*gi 0:=by rw [X];simp [mul_assoc]
      _=_:=by noncomm_ring
  have Z:g 0*U B 0*gi 0=1:=by rw [(initial B).1,mul_one,(I 0 ⟨le_rfl,hR⟩).1]
  exact (forward_unique (transformed_cont CB Cg Ci Cd) hR Z D hs).symm

theorem reverse_covariance {B g gi dg:ℝ→A}(CB:Continuous B)(Cg:Continuous g)
    (Ci:Continuous gi)(Cd:Continuous dg)(Dg:∀s,HasDerivAt g (dg s) s)
    {R:ℝ}(hR:0≤R)
    (I:∀s∈Icc 0 R,g s*gi s=1 ∧ gi s*g s=1){s:ℝ}(hs:s∈Icc 0 R):
    V (transform B g gi dg) s=g 0*V B s*gi s:=by
  let B1:=transform B g gi dg
  have C1:=transformed_cont CB Cg Ci Cd
  have F:=actual_finite_covariance CB Cg Ci Cd Dg hR I hs
  have E:(g 0*V B s*gi s)*U B1 s=1:=by
    dsimp [B1]
    rw [F]
    calc
      _=g 0*V B s*(gi s*g s)*U B s*gi 0:=by noncomm_ring
      _=1:=by rw [(I s hs).2,mul_one,mul_assoc (g 0) (V B s) (U B s),(actual_inverse CB hR hs).1,mul_one,(I 0 ⟨le_rfl,hR⟩).1]
  have J:=congrArg (fun x=>x*V B1 s) E
  rw [mul_assoc,(actual_inverse C1 hR hs).2,mul_one,one_mul] at J
  exact J.symm

#print axioms actual_concatenation
#print axioms actual_finite_covariance
#print axioms reverse_covariance
end AdS5CFT4.Gauge.NonAbelianWilson
