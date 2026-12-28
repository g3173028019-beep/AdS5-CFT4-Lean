import AdS5CFT4.Perturbative.DoubleMagnonWave

/-! # Two colliding extended strings on the physical D3 target

In rescaled worldsheet time T and space U the global target time is sT.
Derive the full sphere EOM, both Virasoro constraints and the localized
spatial stretch (not the global energy density in temporal gauge). -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Double
open Real Penrose CircularString
set_option linter.unusedSimpArgs false
def emb (s v T U : ℝ) (i : Fin 4) :=scalar s v (aaxis i) (baxis i) (daxis i) T U
def VT (s v T U : ℝ) (i : Fin 4) :=deriv (fun t=>emb s v t U i) T
def VU (s v T U : ℝ) (i : Fin 4) :=deriv (fun u=>emb s v T u i) U
def fromBody (t : ℝ) (u : Vec) (D : ℝ) : Four:=rot t (u 0/D) (u 1/D) (u 2/D)

theorem from_obs (t : ℝ) (u : Vec) (D : ℝ) (i : Fin 4) :
    proj (A (aaxis i) (baxis i) t) (B (aaxis i) (baxis i) t) (daxis i) u/D=fromBody t u D i:=by
  fin_cases i <;>simp [proj,A,B,aaxis,baxis,daxis,fromBody,rot] <;>ring

theorem actual_components {v : ℝ} (V : 0<v) (s T U : ℝ) :
    let x:=sinh U;let y:=cosh U;let m:=sinh (v*T);let h:=cosh (v*T);let den:=D v y m
    emb s v T U=fromBody (s*T) (N s v x y m h) den ∧
    VT s v T U=fromBody (s*T) (vel s v x y m h) (den^2) ∧
    VU s v T U=fromBody (s*T) (space s v x y m h) (den^2):=by
  refine ⟨funext (fun i=>from_obs ..),?_,?_⟩
  · funext i;rw [VT,show deriv (fun t=>emb s v t U i) T=(rt s v (aaxis i) (baxis i) (daxis i) T U).d from
      (derivatives V s (aaxis i) (baxis i) (daxis i) T U).1,←from_obs]
    dsimp only [rt,jquot,proj,vel];ring
  · funext i;rw [VU,show deriv (fun u=>emb s v T u i) U=(rx s v (aaxis i) (baxis i) (daxis i) T U).d from
      (derivatives V s (aaxis i) (baxis i) (daxis i) T U).2.2.1,←from_obs]
    dsimp only [rx,jquot,proj,space];ring

theorem lifted_form (t : ℝ) (a b : Vec) (d e : ℝ) :
    d4 (fromBody t a d) (fromBody t b e)=dot a b/(d*e):=by rw [fromBody,fromBody,(frame ..).1];unfold dot;ring

theorem induced {s v : ℝ} (V : 0<v) (S : s^2+v^2=1) (T U : ℝ) :
    let n:=emb s v T U;let A:=VT s v T U;let B:=VU s v T U
    d4 n n=1 ∧ d4 A B=0 ∧ d4 B B=s^2*scaledDensity v T U ∧ d4 A A=s^2*(1-scaledDensity v T U):=by
  dsimp only;obtain ⟨N0,A,B⟩:=actual_components V s T U
  rw [N0,A,B,lifted_form,lifted_form,lifted_form,lifted_form,
    norm_poly S (cosh_sq_sub_sinh_sq U) (cosh_sq_sub_sinh_sq _),
    cross_poly S (cosh_sq_sub_sinh_sq U) (cosh_sq_sub_sinh_sq _),
    space_poly S (cosh_sq_sub_sinh_sq U) (cosh_sq_sub_sinh_sq _),
    time_poly S (cosh_sq_sub_sinh_sq U) (cosh_sq_sub_sinh_sq _)]
  have Z:=(denominator V U T).ne'
  simp only [zero_div];unfold scaledDensity stretch
  refine ⟨?_,trivial,?_,?_⟩ <;>field_simp [Z] <;>ring

theorem actual_string {s v : ℝ} (V : 0<v) (S : s^2+v^2=1) (T U : ℝ) :
    let X:=sixEucl 0 0 (emb s v T U);let A:=sixEucl 0 0 (VT s v T U);let B:=sixEucl 0 0 (VU s v T U)
    inner ℝ X X=1 ∧ inner ℝ A B=0 ∧
    amb (centerV 1 (s*T) s) (centerV 1 (s*T) s)+inner ℝ A A+inner ℝ B B=0 ∧
    inner ℝ B B=s^2*scaledDensity v T U ∧
    ∀i,deriv (deriv (fun t=>emb s v t U i)) T-deriv (deriv (fun u=>emb s v T u i)) U=
      -(inner ℝ A A-inner ℝ B B)*emb s v T U i:=by
  obtain ⟨N,C,B,A⟩:=induced V S T U
  simp only [sixEucl_pair,zero_mul,zero_add,center_induced,N,C,A,B,one_pow,one_mul]
  refine ⟨trivial,trivial,by ring,trivial,?_⟩
  intro i
  have E:=scalar_wave V S (aaxis i) (baxis i) (daxis i) T U
  change _-_ = _ at E
  rw [show s^2*(1-scaledDensity v T U)-s^2*scaledDensity v T U=
       s^2-2*stretch s v (cosh U) (sinh (v*T))/D v (cosh U) (sinh (v*T))^2 by unfold stretch scaledDensity;ring]
  exact E

end AdS5CFT4.Perturbative.GiantMagnon.Double
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Double.actual_string
