import AdS5CFT4.Localization.WallRegularity
/-! # The massless ray converges to the original integral
This is a Lebesgue dominated-convergence statement through every
internal gauge integration, not a definition by analytic continuation.
It allows all external masses to approach a simultaneous collision. -/
open Real MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WallZeroIntegral
open WallHyper WallQuiver WallEnvelope WallRegularity
def t (k:ℕ):ℝ:=1/((k:ℝ)+1)
theorem tpos(k:ℕ):0< t k:=by unfold t;positivity
theorem tlim:Tendsto t atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
def ray(n:ℕ)(b:ℝ)(k:ℕ):=line n (t k*b) (t k)
theorem tail_ray(n:ℕ)(b:ℝ)(k:ℕ):tail (ray (n+1) b k)=ray n (b+1) k:=by
  funext i;unfold tail ray line;simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one];ring
theorem first(n:ℕ)(b:ℝ)(k:ℕ):ray (n+1) b k 0=t k*b:=by simp [ray,line]
theorem phase_cont :Continuous (fun y:ℝ×ℝ ↦phase y.1 y.2):=by unfold phase AdS4CFT3.Oscillatory.char;fun_prop
theorem plane_zero{n:ℕ}(m:E n):plane 0 m=1:=by simp [plane,phase_zero]
theorem hyper_cont {n:ℕ}(x:E n):Continuous (fun y:E (n+1) ↦hypers x y):=by
  unfold hypers c AdS4CFT3.QuantumGas.boltz;fun_prop (disch:=intros;positivity)
theorem bound_one {n:ℕ}(x:E n)(i:Fin n):|x i|≤∑j,|x j|:=Finset.single_le_sum (f:=fun j ↦|x j|) (fun j _ ↦abs_nonneg _) (mem_univ i)
theorem phase_limit {u v:ℕ→ℝ}{a b:ℝ}(U:Tendsto u atTop (𝓝 a))(V:Tendsto v atTop (𝓝 b)):
    Tendsto (fun k ↦phase (u k) (v k)) atTop (𝓝 (phase a b)):=by
  have P:Tendsto (fun k:ℕ ↦u k*(q*v k)) atTop (𝓝 (a*(q*b))):=U.mul (V.const_mul q)
  have Q:Tendsto (fun k:ℕ ↦((u k*(q*v k):ℝ):ℂ)) atTop (𝓝 ((a*(q*b):ℝ):ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp P
  have H:Tendsto (fun k:ℕ ↦Complex.exp (((u k*(q*v k):ℝ):ℂ)*Complex.I)) atTop (𝓝 (Complex.exp (((a*(q*b):ℝ):ℂ)*Complex.I))):=
    Complex.continuous_exp.continuousAt.tendsto.comp (Q.mul_const Complex.I)
  simpa only [phase,AdS4CFT3.Oscillatory.char] using H
set_option maxHeartbeats 350000 in
theorem plane_limit {n:ℕ}{a:ℝ}{m:ℕ→E n}{M:E n}{u:ℕ→ℝ}
    (U:Tendsto u atTop (𝓝 a))(K:∀ i,Tendsto (fun k ↦m k i) atTop (𝓝 (M i))):
    Tendsto (fun k ↦plane (u k) (m k)) atTop (𝓝 (plane a M)):=by
  exact tendsto_finsetProd (f:=fun (i:Fin n)(k:ℕ) ↦phase (u k) (m k i)) (a:=fun i:Fin n ↦phase a (M i)) Finset.univ (fun i _ ↦phase_limit U (K i))
set_option maxHeartbeats 420000 in
theorem approach :∀{n:ℕ}(m:ℕ→E n)(M:E n)(b B:ℝ),
    (∀k i,|m k i|≤ B)→(∀i,Tendsto (fun k ↦m k i) atTop (𝓝 (M i)))→
    Tendsto (fun k ↦Z n (m k) (ray n b k)) atTop (𝓝 (Z n M 0)):=by
  intro n;induction n with
  |zero=>intros;simp [Z]
  |succ n ih=>
    intro m M b B MB MK
    have MM:Tendsto m atTop (𝓝 M):=tendsto_pi_nhds.mpr MK
    have P:Tendsto (fun k ↦t k*b) atTop (𝓝 0):=by simpa using tlim.mul_const b
    let F:=fun (k:ℕ) (x:E n) ↦WallQuiver.inner (m k) (t k*b) (fun w ↦Z n w (ray n (b+1) k)) x
    let F0:=fun x:E n ↦WallQuiver.inner M 0 (fun w ↦Z n w (0:E n)) x
    have lim (x:E n):Tendsto (fun k:ℕ ↦F k x) atTop (𝓝 (F0 x)):=by
        have L:=ih (fun _ ↦x) x (b+1) (∑i,|x i|) (fun _ i ↦bound_one x i) (fun _ ↦tendsto_const_nhds)
        have H: Tendsto (fun k ↦(hypers x (m k):ℂ)) atTop (𝓝 (hypers x M:ℂ)):=
          Complex.continuous_ofReal.continuousAt.tendsto.comp ((hyper_cont x).continuousAt.tendsto.comp MM)
        have Q:Tendsto (fun k ↦plane (-(t k*b)) x) atTop (𝓝 (plane (-0) x)):=plane_limit P.neg (fun _ ↦tendsto_const_nhds)
        exact (((tendsto_const_nhds (x:=(Δ x:ℂ)^2)).mul H).mul Q).mul L
    have D:=tendsto_integral_of_dominated_convergence (F:=F) (f:=F0) (cap n B)
      (fun k ↦by
        apply Measurable.aestronglyMeasurable
        have K:Measurable fun x:E n ↦Z n x (ray n (b+1) k):=(Zmeas n).comp (measurable_id.prodMk measurable_const)
        unfold F WallQuiver.inner Δ hypers c s plane phase AdS4CFT3.Oscillatory.char AdS4CFT3.QuantumGas.pairProd AdS4CFT3.QuantumGas.boltz
        fun_prop (disch:=first | exact K | positivity))
      (cap_L1 _ _)
      (fun k ↦ae_of_all _ fun x ↦envelope (m k) (t k*(b+1)) (t k*b) B (tpos _) (MB k) x)
      (ae_of_all _ lim)
    have PM1:Tendsto (fun k:ℕ ↦plane (t k*b) (m k)) atTop (𝓝 (plane 0 M)):=plane_limit P MK
    have G:=PM1.div_const (n.factorial:ℂ)
    have E0:tail (0:E (n+1))=(0:E n):=by funext i;rfl
    simpa only [Z,first,tail_ray,E0,Pi.zero_apply,F,F0] using G.mul D
#print axioms approach
end AdS5CFT4.Localization.WallZeroIntegral
