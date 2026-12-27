import ReinasTercero.Sucesiones
import ReinasTercero.Doce

/-! # Ensamblaje: de las tres leyes de llegada al enunciado de c₃, sin cambiarlo -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTaylor ReinasGanancia
open ReinasEstabilidad ReinasMalla ReinasExistencia ReinasAnaliticas ReinasPuente
open ReinasEnergia (estacionarios)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

variable {u v : ℕ → ℝ} {m : ℕ}

/-! ## 1. Las sumas de diagramas, a primer orden -/

/-- Constante con error O(1/n²). Se conserva por sumas y productos. -/
def Casi (u : ℕ → ℝ) : Prop := ∃ t, ErrorO 2 fun n => u n - t

theorem casiCte (c : ℝ) : Casi fun _ => c := ⟨c,0,0,le_rfl,fun n _ _ => by simp⟩

theorem Casi.mas (hu : Casi u) (hv : Casi v) : Casi fun n => u n + v n := by
  obtain ⟨s,hs⟩ := hu
  obtain ⟨t,ht⟩ := hv
  refine ⟨s+t,?_⟩
  convert errorMas hs ht using 1
  funext n; ring

theorem Casi.por (hu : Casi u) (hv : Casi v) : Casi fun n => u n * v n := by
  obtain ⟨s,C,N,hC,h⟩ := hu
  obtain ⟨t,ht⟩ := hv
  obtain ⟨D,M,hD,g⟩ := ht
  refine ⟨s*t,C*(|t|+D)+|s| * D,max N M,by positivity,fun n hn hp => ?_⟩
  have h1 := h n (le_of_max_le_left hn) hp
  have h2 := g n (le_of_max_le_right hn) hp
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hp
  have h3 : |v n| ≤ |t|+D := by
    have : D/(n:ℝ)^2 ≤ D := div_le_self hD (one_le_pow₀ hx)
    calc |v n| = |t+(v n-t)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (h2.trans this))
  have e : u n*v n - s*t = (u n-s)*v n + s*(v n-t) := by ring
  dsimp only
  rw [e,add_div]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,mul_comm C,mul_div_assoc,mul_comm]
    exact mul_le_mul h3 h1 (abs_nonneg _) (by positivity)
  · rw [abs_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

theorem casiSuma {ι : Type} (s : Finset ι) {f : ι → ℕ → ℝ} (h : ∀ i ∈ s, Casi (f i)) :
    Casi fun n => ∑ i ∈ s, f i n := by
  induction s using Finset.induction_on with
  | empty => simpa using casiCte 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).mas (ih fun j hj => h j (mem_insert_of_mem hj))

theorem casiLista {ι : Type} (s : List ι) {f : ι → ℕ → ℝ} (h : ∀ i ∈ s, Casi (f i)) :
    Casi fun n => (s.map fun i => f i n).sum := by
  induction s with
  | nil => simpa using casiCte 0
  | cons i s ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h i (by simp)).mas (ih fun j hj => h j (List.mem_cons_of_mem i hj))

theorem casiProducto {ι : Type} (s : List ι) {f : ι → ℕ → ℝ} (h : ∀ i ∈ s, Casi (f i)) :
    Casi fun n => (s.map fun i => f i n).prod := by
  induction s with
  | nil => simpa using casiCte 1
  | cons i s ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (h i (by simp)).por (ih fun j hj => h j (List.mem_cons_of_mem i hj))

theorem Casi.pares (h : Casi u) : Pares 2 u := by
  obtain ⟨t,ht⟩ := h
  have := (ErrorO.pares ht).mas (paresCte 2 t)
  simpa only [sub_add_cancel] using this

/-- Cada diagrama conexo, en la potencia que marca su coste, es una constante salvo O(1/n²). -/
theorem casiDiagrama {j : ℕ} (hj : 1 ≤ j) {D : Diagrama} (hv : D.Valido) (hc : D.Conexo) (h : D.coste = j) :
    Casi fun n => (n:ℝ)^j * valor (Tfis Λlazos n) D := by
  obtain ⟨τ,hτ⟩ := RevisionMallas.diagramaPlano j D hv hc h
  obtain ⟨a,ha⟩ := mallasFisicas.2 j hj D hv hc h 1
  exact ⟨τ,(mallaOnce le_rfl ha hτ).2.2⟩

theorem casiB {j : ℕ} (hj : 1 ≤ j) : Casi fun n => (n:ℝ)^j * B j (Tfis Λlazos n) := by
  let T : ℕ → Tablero := Tfis Λlazos
  have hu : Casi fun n => (n:ℝ)^j * U j (T n) := by
    obtain ⟨s,hs,hU⟩ := rd_U j
    simp only [hU,mul_sum]
    refine casiSuma s fun D hD => ?_
    obtain ⟨h1,h2,_,h3⟩ := (hs D).mp hD
    exact casiDiagrama hj h1 h2 h3
  have hv (i : ℕ) (hi : 1 ≤ i) : Casi fun n => (n:ℝ)^i * V i (T n) := by
    obtain ⟨s,hs,hV⟩ := rd_V i
    simp only [hV,mul_sum]
    refine casiSuma s fun D hD => ?_
    obtain ⟨h1,h2,_,h3⟩ := (hs D).mp hD
    exact casiDiagrama hi h1 h2 h3
  have ht (w : ℕ) : Casi fun n => (n:ℝ)^j * (((-1:ℝ)^(w-1)/(w:ℝ)) *
      ((composiciones w j).map fun c => (c.map fun i => V i (T n)).prod).sum) := by
    have hc (c : List ℕ) (h : c ∈ composiciones w j) :
        Casi fun n => (n:ℝ)^j * (c.map fun i => V i (T n)).prod := by
      have e : (fun n : ℕ => (n:ℝ)^j * (c.map fun i => V i (T n)).prod) =
          fun n : ℕ => (c.map fun i => (n:ℝ)^i * V i (T n)).prod := by
        funext n
        rw [← rd_comp_sum w j c h,rd_pow_prod]
      rw [e]
      exact casiProducto c fun i hi => hv i (PuenteMalla.partesPositivas w j c h i hi)
    have hs := (casiCte ((-1:ℝ)^(w-1)/(w:ℝ))).por (casiLista (composiciones w j) hc)
    convert hs using 1
    funext n
    rw [mul_left_comm,← List.sum_map_mul_left]
  change Casi fun n => (n:ℝ)^j * B j (T n)
  simp only [B,mul_add,mul_sum]
  exact hu.mas (casiSuma (Icc 1 j) fun w _ => ht w)

/-! ## 2. Las filas -/

theorem iterDesde {N : ℕ} (h : ∀ n ≥ N, u n = v n) (K : ℕ) : ∀ n ≥ N, dif2^[K] u n = dif2^[K] v n := by
  induction K generalizing u v with
  | zero => exact h
  | succ K ih =>
    intro n hn
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact ih (fun n hn => by simp only [dif2]; rw [h n hn,h (n+2) (by omega)]) n hn

theorem Pares.desde (h : Pares m u) {N : ℕ} (e : ∀ n ≥ N, v n = u n) : Pares m v := by
  obtain ⟨K,C,M,hC,hM⟩ := h
  exact ⟨K,C,max N M,hC,fun n hn hp => by
    rw [iterDesde e K n (le_of_max_le_left hn)]; exact hM n (le_of_max_le_right hn) hp⟩

theorem filaSuma (j : ℕ) (hj : 1 ≤ j) : ∀ n ≥ 1, filaN j n =
    estacionarios Efis Lfis bfis j n + (n:ℝ)^j * B j (Tfis Λlazos n) + salto j := fun n hn =>
  (normalizacion j n hj hn).2

theorem filaPares {j : ℕ} (hj : 1 ≤ j) (hm : m ≤ 2) (h : Pares m (estacionarios Efis Lfis bfis j)) :
    Pares m (filaN j) :=
  Pares.desde ((h.mas ((casiB hj).pares.baja hm)).mas (paresCte m (salto j))) (filaSuma j hj)

theorem unoB (T : Tablero) : B 1 T = U 1 T + V 1 T := by
  simp [B,composiciones,List.range_succ]

/-- La suma de los doce aportes es b₃. -/
theorem sumaAportes (P : Perfil) : ∑ i, aporte P i = b3 P := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,aporte,b3]
  norm_num
  ring

/-- La parte de χ₃ que toca a un diagrama. -/
def parte (P : Perfil) (D : Diagrama) : ℝ := ∑ i, if D = doce i then aporte P i else 0

theorem sumaPartes (P : Perfil) {s : Finset Diagrama} (h : ∀ i, doce i ∈ s) : ∑ D ∈ s, parte P D = b3 P := by
  unfold parte
  rw [sum_comm,← sumaAportes]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq' s (doce i),if_pos (h i)]

theorem parteDoce (P : Perfil) (i : Fin 12) : parte P (doce i) = aporte P i := by
  unfold parte
  rw [sum_eq_single i (fun j _ hj => if_neg fun e => hj (doceInyectiva e).symm) (by simp),if_pos rfl]

/-- La primera fila sólo ve la paridad y b₃ χ₃. -/
theorem primeraFila (he : LeyEstacionariasPares) (hd : LeyDiagramasPares) (h12 : LeyDoce) {P : Perfil}
    (hP : Fisico P) (hN : Normal P) : Pares 3 fun n => filaN 1 n - b3 P * chi n/(n:ℝ)^2 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp RevisionMallas.tableroRaiz
  obtain ⟨s,hs,hU⟩ := rd_U 1
  obtain ⟨s',hs',hV⟩ := rd_V 1
  have a : Pares 3 fun n => ∑ D ∈ s, (valorN 1 D n - parte P D * chi n/(n:ℝ)^2) := by
    refine paresSuma s fun D hD => ?_
    obtain ⟨h1,h2,_,h3⟩ := (hs D).mp hD
    by_cases h : ∃ i, D = doce i
    · obtain ⟨i,rfl⟩ := h
      rw [parteDoce]
      exact h12 P hP hN i
    · push_neg at h
      have e : parte P D = 0 := sum_eq_zero fun i _ => if_neg (h i)
      simpa only [e,zero_mul,zero_div,sub_zero] using hd D h1 h2 (by simpa using h3) h
  have b : Pares 3 fun n => ∑ D ∈ s', valorN 1 D n := by
    refine paresSuma s' fun D hD => ?_
    obtain ⟨h1,h2,h4,h3⟩ := (hs' D).mp hD
    exact hd D h1 h2 (by simpa using h3) fun i hi => h4 (hi ▸ (doceBien i).2.2.1)
  refine Pares.desde (N := max 1 M) (
    ((he 1 le_rfl (by decide)).mas (a.mas b)).mas (paresCte 3 (salto 1))) fun n hn => ?_
  rw [filaSuma 1 le_rfl n (le_of_max_le_left hn),unoB,hU,hV,hM n (le_of_max_le_right hn),
    ← sumaPartes P fun i => (hs _).mpr ⟨(doceBien i).1,(doceBien i).2.1,(doceBien i).2.2.1,
      by simpa using (doceBien i).2.2.2⟩]
  simp only [valorN,sum_sub_distrib,mul_add,mul_sum,sum_mul,sum_div]
  ring

/-! ## 3. El signo de b₃ -/

theorem continuaCero {a b B : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (
  h : Cero a b B f) : ContinuousOn f (Set.Icc a b) := by
  obtain ⟨g,hg,e⟩ := ReinasGanancia.extension hab h
  have lip : LipschitzWith ⟨B,hg.1⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact hg.2.2 y x
  exact lip.continuous.continuousOn.congr fun x hx => (e x hx).symm

theorem perfilPositivo {P : Perfil} (hP : Fisico P) {r c : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) : 0 < pP P r c := by
  obtain ⟨⟨x,hx,h1⟩,⟨y,hy,h2⟩,⟨z,hz,h3⟩,⟨w,hw,h4⟩⟩ := ReinasEnergia.bandasPos hP
  exact mul_pos (mul_pos (hx.trans_le (h1 r hr)) (hy.trans_le (h2 c hc)))
    (mul_pos (hz.trans_le (h3 _ ⟨by linarith [hr.1,hc.2],by linarith [hr.2,hc.1]⟩))
      (hw.trans_le (h4 _ ⟨by linarith [hr.1,hc.1],by linarith [hr.2,hc.2]⟩)))

theorem perfilContinuo {P : Perfil} (hP : Fisico P) {ρ γ : ℝ → ℝ} {a b : ℝ} (h1 : Continuous ρ)
    (h2 : Continuous γ) (hr : ∀ t ∈ Set.Icc a b, ρ t ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ t ∈ Set.Icc a b, γ t ∈ Set.Icc (0:ℝ) 1) :
    ContinuousOn (fun t => pP P (ρ t) (γ t)) (Set.Icc a b) := by
  obtain ⟨B1,e1⟩ := hP.r
  obtain ⟨B2,e2⟩ := hP.c
  obtain ⟨B3,e3⟩ := hP.d
  obtain ⟨B4,e4⟩ := hP.s
  have c1 := continuaCero (by norm_num) e1
  have c2 := continuaCero (by norm_num) e2
  have c3 := continuaCero (by norm_num) e3
  have c4 := continuaCero (by norm_num) e4
  refine ((c1.comp h1.continuousOn hr).mul (c2.comp h2.continuousOn hc)).mul
    ((c3.comp (h1.sub h2).continuousOn fun t ht => ?_).mul (c4.comp (h1.add h2).continuousOn fun t ht => ?_))
  · have := hr t ht; have := hc t ht
    simp only [Set.mem_Icc] at *
    exact ⟨by linarith,by linarith⟩
  · have := hr t ht; have := hc t ht
    simp only [Set.mem_Icc] at *
    exact ⟨by linarith,by linarith⟩

theorem jrPositiva {P : Perfil} (hP : Fisico P) : 0 < JR P := by
  have r (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) 1) : ∀ t ∈ Set.Icc (0:ℝ) (1/3), x ∈ Set.Icc (0:ℝ) 1 := fun _ _ => h
  have i (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 2/3) : ∀ t ∈ Set.Icc (0:ℝ) (1/3), t+y ∈ Set.Icc (0:ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have i0 : ∀ t ∈ Set.Icc (0:ℝ) (1/3), t ∈ Set.Icc (0:ℝ) 1 := fun t ht => ⟨ht.1,by linarith [ht.2]⟩
  have k1 : (2/3:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have k0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have k2 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have q1 := i (2/3) (by norm_num) le_rfl
  have q2 := i (1/3) (by norm_num) (by norm_num)
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) (by norm_num)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num)]
    exact (((perfilContinuo hP continuous_const continuous_id (r _ k1) i0).mul
      (perfilContinuo hP continuous_const (continuous_id.add continuous_const) (r _ k1) q1)).mul
      (perfilContinuo hP continuous_const continuous_id (r _ k0) i0)).mul
      (perfilContinuo hP continuous_const (continuous_id.add continuous_const) (r _ k2) q2)
  · have ht' := Set.Ioo_subset_Icc_self ht
    exact mul_pos (mul_pos (mul_pos (perfilPositivo hP k1 (i0 t ht')) (perfilPositivo hP k1 (q1 t ht')))
      (perfilPositivo hP k0 (i0 t ht'))) (perfilPositivo hP k2 (q2 t ht'))

theorem jdPositiva {P : Perfil} (hP : Fisico P) : 0 < JD P := by
  have r (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) 1) : ∀ t ∈ Set.Icc (0:ℝ) (2/3), x ∈ Set.Icc (0:ℝ) 1 := fun _ _ => h
  have q : ∀ t ∈ Set.Icc (0:ℝ) (2/3), t+1/3 ∈ Set.Icc (0:ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have i0 : ∀ t ∈ Set.Icc (0:ℝ) (2/3), t ∈ Set.Icc (0:ℝ) 1 := fun t ht => ⟨ht.1,by linarith [ht.2]⟩
  have k1 : (1/3:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have k3 : (2/3:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have k0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have k2 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have c1 : Continuous fun t : ℝ => t+1/3 := continuous_id.add continuous_const
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) (by norm_num)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num)]
    exact (((perfilContinuo hP continuous_id continuous_const i0 (r _ k1)).mul
      (perfilContinuo hP c1 continuous_const q (r _ k3))).mul
      (perfilContinuo hP continuous_id continuous_const i0 (r _ k2))).mul
      (perfilContinuo hP c1 continuous_const q (r _ k0))
  · have ht' := Set.Ioo_subset_Icc_self ht
    exact mul_pos (mul_pos (mul_pos (perfilPositivo hP (i0 t ht') k1) (perfilPositivo hP (q t ht') k3))
      (perfilPositivo hP (i0 t ht') k2)) (perfilPositivo hP (q t ht') k0)

theorem b3Positivo {P : Perfil} (hP : Fisico P) : 0 < b3 P := by
  have := jrPositiva hP; have := jdPositiva hP
  unfold b3; positivity

/-! ## 4. De los cortes a c₃ -/

/-- El corte de la fila menos b₃ χ₃/n². -/
theorem corteResta {a : ℕ → ℕ → ℝ} (h : Corte u a 2) (b : ℝ) :
    Corte (fun n => u n - b * chi n/(n:ℝ)^2) (fun i n => if i = 2 then a 2 n - b * chi n else a i n) 2 := by
  refine ⟨fun i hi => ?_,?_⟩
  · by_cases h2 : i = 2
    · subst h2
      obtain ⟨p,hp,hq⟩ := h.1 2 le_rfl
      refine ⟨p*3,by positivity,fun n => ?_⟩
      have e1 : a 2 (n+p*3) = a 2 n := by
        rw [show n+p*3 = n+p+p+p by ring,hq,hq,hq]
      have e2 : chi ((n+p*3:ℕ):ℤ) = chi n := by
        unfold chi
        congr 2
        push_cast
        exact propext (Int.dvd_add_left (Dvd.intro_left _ rfl))
      simp only [if_true,e1,e2]
    · simpa only [h2,if_false] using h.1 i hi
  · obtain ⟨C,N,hC,g⟩ := h.2
    refine ⟨C,N,hC,fun n hn hp => ?_⟩
    have := g n hn hp
    convert this using 2
    simp only [sumaMalla,sum_range_succ,sum_range_zero]
    norm_num
    ring

/-- Una función periódica en ℤ que se repite al sumar dos es K + B (-1)^z. -/
theorem soloParidad {g : ℤ → ℝ} (hg : ∃ p : ℕ, 0 < p ∧ PeriodoZ g p) (h : ∀ n : ℕ, g (n+2) = g n) :
    ∀ z : ℤ, g z = (g 0 + g 1)/2 + (g 0 - g 1)/2 * (-1)^z := by
  obtain ⟨p,hp,hq⟩ := hg
  have hn : ∀ n : ℕ, g n = (g 0 + g 1)/2 + (g 0 - g 1)/2 * (-1)^(n:ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simp; ring
      | 1 => simp; ring
      | n+2 =>
        have := ih n (by omega)
        push_cast
        rw [h n,this,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]
        norm_num
  have e := identidadZ g (fun z => (g 0 + g 1)/2 + (g 0 - g 1)/2 * (-1)^z) p 2 hp two_pos hq (fun z => by
    dsimp only
    rw [zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]; norm_num) hn
  exact fun z => congrFun e z

/-- ENSAMBLAJE. Las tres leyes de llegada dan el enunciado objetivo. -/
theorem terceroDeLlegada (he : LeyEstacionariasPares) (hd : LeyDiagramasPares) (h12 : LeyDoce) :
    TercerCoeficiente := by
  refine ⟨?_,serieUnica,fun P hP hN => ⟨b3Positivo hP,?_⟩⟩
  · obtain ⟨P,_,_,h1,h2,_⟩ := casoFisico
    exact ⟨P,h1,h2⟩
  obtain ⟨c,hc,hu⟩ := serieUnica
  obtain ⟨A,hA,_,hs⟩ := todoOrden.2.2.2
  have hz := (RevisionMallas.esSerieIff c).mp hc
  have hd3 (n : ℕ) : c 3 n = A 1 2 n + A 2 1 n + A 3 0 n := by
    rw [((hs c hz).1 3 (by decide)).1 n]
    simp [ReinasExistencia.Diagonal,sum_range_succ]
  have g1 := paresDos (primeraFila he hd h12 hP hN) (corteResta (hA 1 le_rfl 2) (b3 P)) le_rfl
  have g2 := paresUno (filaPares (j := 2) (by decide) le_rfl (he 2 (by decide) (by decide))) (
    hA 2 (by decide) 1) le_rfl
  have g3 := paresCero (filaPares (j := 3) (by decide) (by decide) (he 3 (by decide) le_rfl)) (
    hA 3 (by decide) 0)
  let g : ℤ → ℝ := fun z => c 3 z - b3 P * chi z
  have hg : ∃ p : ℕ, 0 < p ∧ PeriodoZ g p := by
    obtain ⟨p,hp,hq⟩ := hc.2.1 3 (by decide)
    refine ⟨p*3,by positivity,fun z => ?_⟩
    have e1 : c 3 (z+(p*3:ℕ)) = c 3 z := by
      rw [show z+((p*3:ℕ):ℤ) = z+p+p+p by push_cast; ring,hq,hq,hq]
    have e2 : chi (z+(p*3:ℕ)) = chi z := by
      unfold chi
      congr 2
      push_cast
      exact propext (Int.dvd_add_left (Dvd.intro_left _ rfl))
    simp only [g,e1,e2]
  have h2 (n : ℕ) : g (n+2) = g n := by
    have a := g1 n
    simp only [if_true] at a
    push_cast at a
    have e := hd3 (n+2)
    push_cast at e
    simp only [g]
    rw [e,hd3 n]
    have := g2 n; have := g3 n
    linarith
  have hf := soloParidad hg h2
  refine ⟨(g 0+g 1)/2,(g 0-g 1)/2,fun c' hc' z => ?_⟩
  rw [hu c' hc',← hf z]
  simp only [g]; ring

/-! ## 5. Desde las leyes de base y las reducciones -/

/-- Seis leyes de base y siete reducciones dan `thm:third`. -/
theorem tercero (h1 : LeyParalelos) (h2 : LeyMargen) (h3 : LeySumaLineas) (h4 : LeyPerfilRegular)
    (h5 : LeyForma) (h6 : LeySimetria) (rI : ReduccionInversa) (rM : ReduccionMasasRegular)
    (rH : ReduccionHilos) (rL : ReduccionLazos) (rE : ReduccionEstacionariasPares)
    (rD : ReduccionDiagramasPares) (r12 : ReduccionDoce) : TercerCoeficiente := by
  have hI : LeyInversaRegular := rI h2 h3 h4
  have hM : LeyMasasRegular := rM h2 h4 hI
  have hH : LeyHilos := rH h4 hM
  exact terceroDeLlegada (rE h1 h2 hI hM (rL h1 h4 hM)) (rD h1 hM hH h5) (r12 h1 hM hH h6)

end
end ReinasTercero
#print axioms ReinasTercero.terceroDeLlegada
#print axioms ReinasTercero.tercero
