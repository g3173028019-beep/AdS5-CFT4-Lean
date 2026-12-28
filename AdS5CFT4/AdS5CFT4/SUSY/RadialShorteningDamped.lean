import AdS5CFT4.SUSY.RadialShorteningWard

/-! The measured second-supercharge scalar descendant
correlator determines all visible primary aggregate
weights away from its two actual null walls Δ=r,r+2.
Use a fixed positive radial reference shift to control
even the polynomially growing descendant norms before
applying the proved infinite discrete Laplace inverse.
Local finiteness of visible dimensions is explicit.
No individual coincident primary multiplicity is inferred. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialShortening
open Super.Gap RadialSpectralInverse Real Filter Set
open scoped Topology InnerProductSpace
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {side:Bool}{R:Rep side V}{wall:ℝ}(d:Packet R wall)

lemma actual_second_cells_summable{t:ℝ}(T:0<t):
    Summable (fun n=>secondWeight d n*exp (-t*d.energy n)):=by
  simp_rw [second_cell_poly]
  exact (((seqMoment_summable d 2 T).mul_left (1/4:ℝ)).sub
    ((seqMoment_summable d 1 T).mul_left ((2*wall+2)/4))).add
    ((seqMoment_summable d 0 T).mul_left (wall*(wall+2)/4))

theorem actual_second_mass_read{t:ℝ}(T:0<t):
    laplace (massSecond d) t=exp t*secondRead d t:=by
  rw [secondRead_unshift]
  have H:=group_sum d.energy (fun n=>secondWeight d n*exp (-t*d.energy n))
    (actual_second_cells_summable d T)
    (fun n=>mul_nonneg (sq_nonneg _) (exp_pos _).le)
  rw [←H.2]
  unfold laplace
  apply tsum_congr
  intro e
  exact (group_weighted d.energy (secondWeight d) (fun e=>exp (-t*e)) e).symm

def weightedSecond(a e:ℝ):ℝ:=massSecond d e*exp (-a*e)

lemma weightedSecond_nonneg(a e:ℝ):0≤weightedSecond d a e:=
  mul_nonneg (secondMass_nonneg d e) (exp_pos _).le

theorem weightedSecond_absolute{a:ℝ}(A:0<a):
    Summable (fun e=>‖weightedSecond d a e‖):=by
  simp_rw [Real.norm_of_nonneg (weightedSecond_nonneg d a _)]
  have H(e:ℝ):weightedSecond d a e=(1/4:ℝ)*momentCell (mass d) 2 e a-
      ((2*wall+2)/4)*momentCell (mass d) 1 e a+
      (wall*(wall+2)/4)*momentCell (mass d) 0 e a:=by
    unfold weightedSecond momentCell
    rw [actual_second_filter]
    unfold filter₂ κ
    simp
    ring
  simp_rw [H]
  have M(k:ℕ):Summable (fun e=>momentCell (mass d) k e a):=
    actual_moment_summable (mass d) (mass_summable d) (mass_nonnegative_support d) k A
  exact (((M 2).mul_left (1/4:ℝ)).sub ((M 1).mul_left ((2*wall+2)/4))).add
    ((M 0).mul_left (wall*(wall+2)/4))

lemma weightedSecond_negative(a e:ℝ)(H:e<0):weightedSecond d a e=0:=by
  rw [weightedSecond,actual_second_filter,mass_nonnegative_support d e H,mul_zero,zero_mul]

lemma weightedSecond_finite(a:ℝ)(F:∀b:ℝ,{e:ℝ|e≤b∧mass d e≠0}.Finite):
    ∀b:ℝ,{e:ℝ|e≤b∧weightedSecond d a e≠0}.Finite:=by
  intro b
  apply (F b).subset
  intro e E
  rcases E with ⟨L,N⟩
  refine ⟨L,?_⟩
  intro H
  apply N
  rw [weightedSecond,actual_second_filter,H,mul_zero,zero_mul]

lemma actual_reference_shift(a t:ℝ):
    laplace (weightedSecond d a) t=laplace (massSecond d) (a+t):=by
  unfold laplace weightedSecond
  apply tsum_congr
  intro e
  rw [mul_assoc,←exp_add]
  congr 3
  ring

#print axioms actual_second_mass_read
#print axioms weightedSecond_absolute
end AdS5CFT4.SUSY.RadialShortening
