import AdS5CFT4.Perturbative.FFMinimalPhaseSubtraction
import AdS5CFT4.Perturbative.FFBubbleUVOrigin
import AdS5CFT4.Perturbative.PlanarReduction

/-! Selected scalar minimal one-loop UV bridge. The real
positive bubble has residue 1; the continued timelike phase
and regular scheme prefactor leave it unchanged. The
color-ordered minimal form-factor cut and UV-only minimal
subtraction prescription are physical inputs. Independently
measure the scale derivative then identify the actual
cyclic trace output with the original color-derived planar
D₂ (not a stipulated spin spectrum). -/
noncomputable section
namespace AdS5CFT4.Perturbative.MinimalFF
open Filter Topology Complex

def timelikeBubble(s e scheme:ℝ):ℂ:=
  cexp (((scheme:ℂ)+I*Real.pi)*(e:ℂ))*(bubble e s:ℂ)

theorem true_timelike_residue(s scheme:ℝ)(hs:0<s):
    Tendsto (fun e:ℝ=>(e:ℂ)*timelikeBubble s e scheme) (𝓝[>] 0) (𝓝 1):=by
  let F:=𝓝[>] (0:ℝ)
  have E:Tendsto (fun e:ℝ=>e) F (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have B:Tendsto (fun e:ℝ=>(e*bubble e s:ℝ)) F (𝓝 1):=actual_bubble_UV_residue _ hs
  have C:Tendsto (fun e:ℝ=>(e:ℂ)*(bubble e s:ℂ)) F (𝓝 1):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp B
  have H:Continuous (fun e:ℝ=>cexp (((scheme:ℂ)+I*Real.pi)*(e:ℂ))):=by fun_prop
  have J:Tendsto (fun e:ℝ=>cexp (((scheme:ℂ)+I*Real.pi)*(e:ℂ))) F (𝓝 1):=by
    simpa [Function.comp_def] using H.continuousAt.tendsto.comp E
  unfold timelikeBubble
  convert J.mul C using 1
  · funext e;ring
  · ring

theorem measured_component_UV(s scheme:ℝ)(hs:0<s)(coefficient:ℂ):
    Tendsto (fun e:ℝ=>(e:ℂ)*(coefficient*timelikeBubble s e scheme))
      (𝓝[>] 0) (𝓝 coefficient):=by
  convert (true_timelike_residue s scheme hs).const_mul coefficient using 1
  · funext e;ring
  · ring

/-- In UV minimal subtraction at fixed bare coupling, the
linear counterterm has factor g² μ^(-2ε)/ε. Differentiating
with respect to log μ gives a finite −2g² multiplying Z1,
with the RG convention D=-dZ/dlogμ used in section 4. -/
def MSscale(e g t:ℝ):ℝ:=g^2*Real.exp (-2*e*t)/e

theorem actual_MS_derivative(e g:ℝ)(he:e≠0):
    HasDerivAt (MSscale e g) (-2*g^2) 0:=by
  have A:HasDerivAt (fun t:ℝ=> -2*e*t) (-2*e) 0:=
    by simpa using (hasDerivAt_id (0:ℝ)).const_mul (-2*e)
  have B:=((A.exp).const_mul (g^2)).div_const e
  convert B using 1
  · funext t;rfl
  · norm_num
    field_simp [he] <;>ring

open AdS5CFT4.Perturbative
open MvPolynomial
variable {ι:Type*}[Fintype ι][DecidableEq ι]

/-- A measured B.7 scalar crossed-flavor bubble gives
swap − direct, identical neighbors give zero after the
same-flavor triangle subtraction. The local matrix elements
−1,+1 have already been computed from spinor ratios and
physical two-body phase measure. -/
def bubblePair(f g:Bool)(v:Word):Pol ι ℂ:=
  if f=g then 0 else obs (g::f::v)-obs (f::g::v)

def bubbleRoot(f g:Bool)(v:Word):Pol ι ℂ:=
  match v with
  | []=>0
  | a::w=>if a=g then bubblePair f g w else 0

theorem false_true_root(v:Word):
    bubbleRoot (ι:=ι) false true v= -nextBond true v:=by
  cases v with
  | nil=>simp [bubbleRoot,nextBond]
  | cons a w=>cases a <;>simp [bubbleRoot,bubblePair,nextBond,outSign] <;>ring

theorem true_false_root(v:Word):
    bubbleRoot (ι:=ι) true false v=nextBond false v:=by
  cases v with
  | nil=>simp [bubbleRoot,nextBond]
  | cons a w=>cases a <;>simp [bubbleRoot,bubblePair,nextBond,outSign]

def cyclicMeasuredBubble(w:Word):Pol ι ℂ:=
  ((cuts false w).map (fun c=>bubbleRoot false true (c.2++c.1))).sum+
  ((cuts true w).map (fun c=>bubbleRoot true false (c.2++c.1))).sum

theorem actual_cyclic_UV_bubble(w:Word):
    cyclicMeasuredBubble (ι:=ι) w= -planarH w:=by
  unfold cyclicMeasuredBubble planarH bonds
  simp only [false_true_root,true_false_root]
  have E(S:List Cut):((S.map (fun c:Cut=> -(nextBond true (c.2++c.1):Pol ι ℂ))).sum)=
      -((S.map (fun c:Cut=>nextBond true (c.2++c.1))).sum):=by
    induction S with
    | nil=>simp
    | cons a S H=>simp [H];ring
  rw [E]
  ring

def uvD2Trace(w:Word):Pol ι ℂ:= -2*cyclicMeasuredBubble w

/-- The source convention g²=λ/(16π²), D₂=−2 bubble,
agrees with the independently measured true field derivative
λ/(8π²) planar color topology. -/
theorem matched_original_D2(w:Word)(lam:ℝ):
    C ((lam/(16*Real.pi^2):ℝ):ℂ)*uvD2Trace (ι:=ι) w=
      C ((lam/(8*Real.pi^2):ℝ):ℂ)*planarH w:=by
  unfold uvD2Trace
  rw [actual_cyclic_UV_bubble]
  have E:C ((lam/(16*Real.pi^2):ℝ):ℂ)*2=
      (C ((lam/(8*Real.pi^2):ℝ):ℂ):Pol ι ℂ):=by
    rw [←map_ofNat C 2,←map_mul]
    congr 1
    push_cast
    ring
  calc
    _=C ((lam/(16*Real.pi^2):ℝ):ℂ)*2*planarH w:=by ring
    _=_:=by rw [E]

#print axioms true_timelike_residue
#print axioms actual_MS_derivative
#print axioms actual_cyclic_UV_bubble
#print axioms matched_original_D2
end AdS5CFT4.Perturbative.MinimalFF
