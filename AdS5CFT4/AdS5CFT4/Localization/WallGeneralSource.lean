import AdS5CFT4.Localization.WallGaussianPair
import AdS5CFT4.Localization.WallObservable
/-! Arbitrary trace-free finite Weyl-antisymmetrized probe direction v,
not the special Weyl vector ρ used to extract the Vandermonde.
The half-Gaussian normal-order factor produces the exact metaplectic
source transformation (complex source parameter on the output). -/
noncomputable section
open Real Complex Matrix Finset MeasureTheory
open scoped RealInnerProductSpace Topology
namespace AdS5CFT4.Localization.WallGeneralSource
open WallCartan WallHyper WallRootLimit WallGaussianPair WallObservable WallGlue

def raw{n:ℕ}(t:ℂ)(v x:C n):ℂ:=
  ∑w:Equiv.Perm (Fin n),eps w*Complex.exp (iq*t*((inner ℝ (weyl w v) x):ℂ))

def halfSpur{n:ℕ}(s t:ℂ)(v:C n):ℂ:=
  Complex.exp ((π:ℂ)/(2*s)*t^2*((‖v‖^2:ℝ):ℂ))

def packet{n:ℕ}(s t:ℂ)(v x:C n):ℂ:=W s x*halfSpur s t v*raw t v x

theorem raw_matrix{n:ℕ}(t:ℂ)(v x:C n):
    raw t v x=(Matrix.of (fun i k:Fin n↦Complex.exp (iq*t*(coord v k:ℂ)*(coord x i:ℂ)))).det:=by
  rw [←Matrix.det_transpose,Matrix.det_apply']
  unfold raw
  apply sum_congr rfl;intro w _
  congr 1
  change _=∏i:Fin n,Complex.exp (iq*t*(coord v (w i):ℂ)*(coord x i:ℂ))
  rw [←Complex.exp_sum]
  congr 1
  have H:inner ℝ (weyl w v) x=∑i:Fin n,coord v (w i)*coord x i:=by
    change inner ℝ (weyl w v).val x.val=_
    rw [PiLp.inner_apply]
    apply sum_congr rfl;intro i _
    change coord x i*coord v (w i)=_
    ring
  rw [H]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  ring

theorem raw_alt{n:ℕ}(t:ℂ)(v:C n):Alt (raw t v):=by
  intro w x
  rw [raw_matrix,raw_matrix]
  exact Matrix.det_permute w (Matrix.of (fun i k:Fin n↦Complex.exp (iq*t*(coord v k:ℂ)*(coord x i:ℂ))))

theorem packet_alt{n:ℕ}(s t:ℂ)(v:C n):Alt (packet s t v):=by
  intro w x
  unfold packet W
  rw [(weyl w).norm_map,raw_alt t v w x]
  ring

theorem source_phase{n:ℕ}(t:ℝ)(v x:C n)(w:Equiv.Perm (Fin n)):
    Complex.exp (iq*(t:ℂ)*((inner ℝ (weyl w v) x):ℂ))=chi x (t•weyl w v):=by
  have J:inner ℝ x (t•weyl w v)=t*inner ℝ (weyl w v) x:=by
    calc _=t*inner ℝ x (weyl w v):=real_inner_smul_right x (weyl w v) t
         _=_:=by rw [real_inner_comm x (weyl w v)]
  unfold chi iq q
  rw [J]
  congr 1
  push_cast
  ring

theorem raw_shift{n:ℕ}(t:ℝ)(v x m:C n):
    chi x m*raw (t:ℂ) v x=∑w:Equiv.Perm (Fin n),eps w*chi x (m+t•weyl w v):=by
  unfold raw
  rw [mul_sum]
  apply sum_congr rfl;intro w _
  rw [source_phase,WallGaussianPair.shift]
  have E:Complex.exp (iq*(t:ℂ)*((inner ℝ (weyl w v) x):ℂ))=chi x (t•weyl w v):=source_phase t v x w
  rw [E]
  ring

theorem source_integrable{n:ℕ}{s:ℂ}(S0:0<s.re)(t:ℝ)(v:C n):
    Integrable (packet s (t:ℂ) v):=by
  have E(x:C n):packet s (t:ℂ) v x=
      halfSpur s (t:ℂ) v*∑w:Equiv.Perm (Fin n),eps w*(chi x (t•weyl w v)*W s x):=by
    unfold packet raw
    calc _=halfSpur s (t:ℂ) v*(W s x*∑w:Equiv.Perm (Fin n),eps w*Complex.exp (iq*(t:ℂ)*((inner ℝ (weyl w v) x):ℂ))):=by ring
         _=_:=by
          rw [mul_sum]
          congr 1
          apply sum_congr rfl;intro w _
          rw [source_phase]
          ring
  have J:=integrable_finsetSum (univ:Finset (Equiv.Perm (Fin n)))
    (fun w _↦(WallGaussianPair.L1 S0 (t•weyl w v)).const_mul (eps w))
  exact (J.const_mul (halfSpur s (t:ℂ) v)).congr (Filter.Eventually.of_forall (fun x↦(E x).symm))

theorem normal_spur{n:ℕ}{s:ℂ}(S0:s≠0)(t:ℝ)(v:C n):
    halfSpur s (t:ℂ) v*Complex.exp (-(π:ℂ)*s⁻¹*(t:ℂ)^2*((‖v‖^2:ℝ):ℂ))=
       halfSpur s⁻¹ (Complex.I*(t:ℂ)/s) v:=by
  unfold halfSpur
  rw [←Complex.exp_add]
  congr 1
  field_simp [S0]
  ring_nf
  rw [I_sq]
  ring

theorem raw_transform_param{n:ℕ}{s:ℂ}(S0:s≠0)(t:ℝ)(v m:C n):
    (∑w:Equiv.Perm (Fin n),eps w*Complex.exp (-(q:ℂ)/s*(t:ℂ)*((inner ℝ (weyl w v) m):ℂ)))=
      raw (Complex.I*(t:ℂ)/s) v m:=by
  unfold raw iq
  apply sum_congr rfl;intro w _
  congr 2
  field_simp [S0]
  ring_nf
  rw [I_sq]
  ring

theorem actual_fourier{n:ℕ}{s:ℂ}(S0:0<s.re)(t:ℝ)(v m:C n):
    (∫x:C n,chi x m*packet s (t:ℂ) v x)=z n s*packet s⁻¹ (Complex.I*(t:ℂ)/s) v m:=by
  have SN:s≠0:=by intro H;rw [H] at S0;simp at S0
  have E(x:C n):chi x m*packet s (t:ℂ) v x=
      halfSpur s (t:ℂ) v*∑w:Equiv.Perm (Fin n),eps w*(chi x (m+t•weyl w v)*W s x):=by
    unfold packet
    calc _=halfSpur s (t:ℂ) v*((chi x m*raw (t:ℂ) v x)*W s x):=by ring
         _=_:=by
          rw [raw_shift,sum_mul]
          congr 1
          apply sum_congr rfl;intro w _
          ring
  simp_rw [E,integral_const_mul]
  rw [integral_finsetSum _ (fun w _↦(WallGaussianPair.L1 S0 (m+t•weyl w v)).const_mul (eps w))]
  simp_rw [integral_const_mul,gaussian S0,WallGaussianPair.square,LinearIsometryEquiv.norm_map]
  have F: (∑w:Equiv.Perm (Fin n),eps w*(z n s*(W s⁻¹ m*Complex.exp (-(π:ℂ)*s⁻¹*(t:ℂ)^2*((‖v‖^2:ℝ):ℂ))*
      Complex.exp (-(q:ℂ)/s*(t:ℂ)*((inner ℝ (weyl w v) m):ℂ)))))=
      (z n s*W s⁻¹ m*Complex.exp (-(π:ℂ)*s⁻¹*(t:ℂ)^2*((‖v‖^2:ℝ):ℂ)))*
      ∑w:Equiv.Perm (Fin n),eps w*Complex.exp (-(q:ℂ)/s*(t:ℂ)*((inner ℝ (weyl w v) m):ℂ)):=by
    rw [mul_sum]
    apply sum_congr rfl;intro w _
    ring
  rw [F,raw_transform_param SN]
  unfold packet
  rw [show halfSpur s (t:ℂ) v*(z n s*W s⁻¹ m*Complex.exp (-(π:ℂ)*s⁻¹*(t:ℂ)^2*((‖v‖^2:ℝ):ℂ))*
      raw (Complex.I*(t:ℂ)/s) v m)=
     z n s*(W s⁻¹ m*(halfSpur s (t:ℂ) v*Complex.exp (-(π:ℂ)*s⁻¹*(t:ℂ)^2*((‖v‖^2:ℝ):ℂ)))*raw (Complex.I*(t:ℂ)/s) v m) by ring,
     normal_spur SN]

#print axioms raw_alt
#print axioms actual_fourier
end AdS5CFT4.Localization.WallGeneralSource
