import AdS5CFT4.Perturbative.MagnonPhysicalReverse
/-! # Consistency of the actual two-body asymptotic periodic equations.
At a fixed positive integer length the Bethe--Yang transport has the
physical plane-wave translation factor, the residual matrix interchange
already derived, the graded cyclic identification and a separate scalar
phase. The Bethe--Yang approximation and multiplicative scalar inverse
are inputs, not a derivation of finite-volume wrapping or of the dressing
phase. Level matching makes the two transport equations consistent. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
open Complex Real
set_option backward.isDefEq.respectTransparency false
def scaleWave (z:ℂ) (w:Tensor):Tensor:=fun x y=>z*w x y
def gradedFlip (w:Tensor):Tensor:=fun x y=>sg (x.1 && y.1)*w y x
theorem flip_square (w:Tensor):gradedFlip (gradedFlip w)=w:=by
  funext x y;rcases x with ⟨p,i⟩;rcases y with ⟨q,j⟩;cases p <;>cases q <;>simp [gradedFlip,sg]
theorem flip_scale (z:ℂ) (w:Tensor):gradedFlip (scaleWave z w)=scaleWave z (gradedFlip w):=by funext x y;unfold gradedFlip scaleWave;ring
theorem norm_scale (g p q:ℝ) (z:ℂ) (w:Tensor):normalizedPhysical g p q (scaleWave z w)=scaleWave z (normalizedPhysical g p q w):=by
  have J (a b:ℂ) (x:Tensor):gauge a b (scaleWave z x)=scaleWave z (gauge a b x):=by funext i j;unfold gauge scaleWave;ring
  have S (r:Channels) (f:Tensor):scatter r (scaleWave z f)=scaleWave z (scatter r f):=by funext i j;exact scatter_scalar _ _ _ _ _
  unfold normalizedPhysical scalarIntertwiner physicalScatter scaledScatter
  rw [J]
  have K (a:ℂ) (f:Tensor): (fun x y=>a*scaleWave z f x y)=scaleWave z (fun x y=>a*f x y):=by funext x y;unfold scaleWave;ring
  rw [S,K,J]
theorem scale_comp (a b:ℂ) (w:Tensor):scaleWave a (scaleWave b w)=scaleWave (a*b) w:=by funext x y;unfold scaleWave;ring
theorem marker_integer (L:ℕ) (p:ℝ):phase ((L:ℝ)*p)=phase p^L:=by
  induction L with
  | zero=>simp [phase]
  | succ n I=>push_cast;rw [add_mul,one_mul,phase_add,I,pow_succ]
theorem two_length_phases (L:ℕ) (p q:ℝ) (H:phase (p+q)=1):phase ((L:ℝ)*p)*phase ((L:ℝ)*q)=1:=by
  rw [←phase_add,←mul_add,marker_integer,H,one_pow]
def around12 (g p q:ℝ) (L:ℕ) (σ:ℂ) (w:Tensor):Tensor:=
  scaleWave (phase ((L:ℝ)*p)*σ) (gradedFlip (normalizedPhysical g p q w))
def around21 (g p q:ℝ) (L:ℕ) (τ:ℂ) (w:Tensor):Tensor:=
  scaleWave (phase ((L:ℝ)*q)*τ) (normalizedPhysical g q p (gradedFlip w))
theorem two_transport (g p q:ℝ) (L:ℕ) (σ τ:ℂ)
    (A:normPhysical g p q≠0) (B:normPhysical g q p≠0) (S:σ*τ=1)
    (H:phase (p+q)=1) (w:Tensor):
    around21 g p q L τ (around12 g p q L σ w)=w:=by
  rw [around21,around12,flip_scale,flip_square,norm_scale,actual_physical_reverse _ _ _ A B,scale_comp]
  have E:(phase ((L:ℝ)*q)*τ)*(phase ((L:ℝ)*p)*σ)=1:=by
    calc _=(phase ((L:ℝ)*p)*phase ((L:ℝ)*q))*(σ*τ):=by ring
         _=1:=by rw [two_length_phases _ _ _ H,S,mul_one]
  rw [E];funext x y;simp [scaleWave]
theorem periodic_consistency (g p q:ℝ) (L:ℕ) (σ τ:ℂ)
    (A:normPhysical g p q≠0) (B:normPhysical g q p≠0) (S:σ*τ=1)
    (H:phase (p+q)=1) (w:Tensor) (W:around12 g p q L σ w=w):
    around21 g p q L τ w=w:=by simpa only [W] using two_transport g p q L σ τ A B S H w
theorem highest_scatter_all (r:Channels):scatter r bb0=scaleWave (r.a+r.b) bb0:=by
  funext x y;rcases x with ⟨p,i⟩;rcases y with ⟨q,j⟩
  cases p <;>cases i <;>cases q <;>cases j <;>simp [scatter,bb0,scaleWave,eps,sg]
theorem highest_gauge (a b:ℂ):gauge a b bb0=bb0:=by
  funext x y;rcases x with ⟨p,i⟩;rcases y with ⟨q,j⟩
  cases p <;>cases i <;>cases q <;>cases j <;>simp [gauge,weight,bb0]
theorem highest_normalized (g p q:ℝ) (N:normPhysical g p q≠0):normalizedPhysical g p q bb0=bb0:=by
  unfold normalizedPhysical scalarIntertwiner physicalScatter scaledScatter
  rw [highest_gauge]
  have J:scatter (solution g (Up p) (Up q) (Cp g p/Ap g p) (Cp g q/Ap g q)) bb0=
      scaleWave (normPhysical g p q) bb0:=by rw [highest_scatter_all,normalization];rfl
  rw [J]
  have K:(fun x y=>(normFactor g (Up p) (Up q) (cp g p) (cp g q))⁻¹*scaleWave (normPhysical g p q) bb0 x y)=bb0:=by
    funext x y;change (normPhysical g p q)⁻¹*(normPhysical g p q*bb0 x y)=bb0 x y
    rw [←mul_assoc,inv_mul_cancel₀ N,one_mul]
  rw [K,highest_gauge]
theorem highest_flip:gradedFlip bb0=bb0:=by
  funext x y;rcases x with ⟨p,i⟩;rcases y with ⟨q,j⟩
  cases p <;>cases i <;>cases q <;>cases j <;>simp [gradedFlip,bb0,sg]
theorem highest_quantization (g p q:ℝ) (L:ℕ) (σ:ℂ) (N:normPhysical g p q≠0):
    around12 g p q L σ bb0=bb0 ↔ phase ((L:ℝ)*p)*σ=1:=by
  rw [around12,highest_normalized _ _ _ N,highest_flip]
  constructor
  · intro E;have J:=congrFun (congrFun E (false,false)) (false,false);simpa [scaleWave,bb0] using J
  · intro E;rw [E];funext x y;simp [scaleWave]
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.two_transport
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.highest_quantization
