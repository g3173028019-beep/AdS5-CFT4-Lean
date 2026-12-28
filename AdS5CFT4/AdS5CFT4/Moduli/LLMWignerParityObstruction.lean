import AdS5CFT4.Localization.Hermite
noncomputable section
open MeasureTheory ProbabilityTheory Polynomial Real Finset Filter Set
open scoped BigOperators Topology
namespace AdS5CFT4.Moduli.LLMWignerParity
open AdS5CFT4.Localization

def orb(n:ℕ)(x:ℝ):ℝ:=(hermiteR n).eval x
theorem orbRec(n:ℕ)(x:ℝ):orb (n+2) x=x*orb (n+1) x-((n+1:ℕ):ℝ)*orb n x:=by
  unfold orb
  rw [hermiteR_raise (n+1),hermiteR_lower n]
  simp

theorem orbParity(n:ℕ)(x:ℝ):orb n (-x)=(-1:ℝ)^n*orb n x:=by
  induction n using Nat.twoStepInduction with
  | zero=>simp [orb]
  | one=>simp [orb,hermiteR_raise,hermiteR_zero]
  | more n h0 h1=>rw [orbRec n (-x),orbRec n x,h0,h1];simp only [pow_succ];ring

def wf(n:ℕ)(x:ℝ):ℝ:=sqrt (gaussianPDFReal 0 1 x/(n.factorial:ℝ))*orb n x

theorem gaussian_even(x:ℝ):gaussianPDFReal 0 1 (-x)=gaussianPDFReal 0 1 x:=by
  simp [gaussianPDFReal,neg_sq]

theorem actual_wave_pair(n:ℕ)(x:ℝ):wf n x*wf n (-x)=
    gaussianPDFReal 0 1 x*(orb n x*orb n (-x))/(n.factorial:ℝ):=by
  unfold wf
  rw [gaussian_even]
  calc _=(sqrt (gaussianPDFReal 0 1 x/(n.factorial:ℝ)))^2*(orb n x*orb n (-x)):=by ring
    _=_:=by rw [sq_sqrt (div_nonneg (gaussianPDFReal_nonneg 0 1 x) (by positivity))];ring

theorem measured_gram(n:ℕ):(∫x:ℝ,gaussianPDFReal 0 1 x*(orb n x*orb n x))=(n.factorial:ℝ):=by
  have A:(∫x:ℝ,orb n x*orb n x ∂stdGaussian)=(n.factorial:ℝ):=by
    simpa [hermiteGram,gaussianPoly,orb] using hermiteGram_zero_source n n
  rw [stdGaussian,integral_gaussianReal_eq_integral_smul (by norm_num:(1:NNReal)≠0)] at A
  simpa [smul_eq_mul] using A

theorem actual_single_origin(n:ℕ):(∫x:ℝ,wf n x*wf n (-x))=(-1:ℝ)^n:=by
  have E:(fun x:ℝ=>wf n x*wf n (-x))=fun x=>((-1:ℝ)^n/(n.factorial:ℝ))*(gaussianPDFReal 0 1 x*(orb n x*orb n x)):=by
    funext x;rw [actual_wave_pair,orbParity];ring
  rw [E,integral_const_mul,measured_gram]
  field_simp [show (n.factorial:ℝ)≠0 by positivity]

theorem actual_pair_integrable(n:ℕ):Integrable (fun x:ℝ=>wf n x*wf n (-x)) volume:=by
  by_contra H
  have J:=actual_single_origin n
  rw [integral_undef H] at J
  exact (pow_ne_zero n (by norm_num : (-1:ℝ)≠0)) J.symm

def density(S:Finset ℕ)(x y:ℝ):ℝ:=∑n∈S,wf n x*wf n y
def origin(S:Finset ℕ):ℝ:=2*(∫x:ℝ,density S x (-x))
theorem actual_origin(S:Finset ℕ):origin S=2*∑n∈S,(-1:ℝ)^n:=by
  unfold origin density
  rw [integral_finsetSum _ (fun n _=>actual_pair_integrable n)]
  simp_rw [actual_single_origin]

def oddBand(N:ℕ):Finset ℕ:=(range N).image (fun n=>2*n+1)
def evenBand(N:ℕ):Finset ℕ:=(range N).image (fun n=>2*n)
theorem band_count(N:ℕ):(oddBand N).card=N ∧ (evenBand N).card=N:=by
  unfold oddBand evenBand
  constructor <;> rw [Finset.card_image_of_injective _ (fun a b H=>by omega),Finset.card_range]
theorem odd_origin(N:ℕ):origin (oddBand N)= -2*(N:ℝ):=by
  rw [actual_origin,oddBand,Finset.sum_image (fun a _ b _ H=>by omega)]
  simp [pow_add,pow_mul]

theorem even_origin(N:ℕ):origin (evenBand N)=2*(N:ℝ):=by
  rw [actual_origin,evenBand,Finset.sum_image (fun a _ b _ H=>by omega)]
  simp [pow_mul]

theorem odd_boundary_invalid {N:ℕ}(hn:0<N):1/4-(1/2-origin (oddBand N))^2<0:=by
  rw [odd_origin]
  have Np:0<(N:ℝ):=by exact_mod_cast hn
  nlinarith [sq_nonneg (N:ℝ)]

theorem odd_small_height {N:ℕ}(hn:0<N)(u:ℝ→ℝ)
    (H:Tendsto u (𝓝[>]0) (𝓝 (origin (oddBand N)))):
    ∀ᶠ y in 𝓝[>]0,u y<0:=by
  have V:origin (oddBand N)<0:=by
    rw [odd_origin]
    have Np:0<(N:ℝ):=by exact_mod_cast hn
    linarith
  exact H.eventually (gt_mem_nhds V)
#print axioms orbParity
#print axioms measured_gram
#print axioms actual_single_origin
#print axioms actual_origin
#print axioms odd_origin
#print axioms even_origin
#print axioms odd_boundary_invalid
#print axioms odd_small_height
end AdS5CFT4.Moduli.LLMWignerParity
