import ReinasFormulas.PalabrasMalla

/-! # Cadenas de casillas, abiertas o cerradas

En una cadena cada casilla v se recorre entrando por su línea de la familia F v y saliendo por la de la familia
G v, con F v ≠ G v. Cada unión j dice que la línea de salida de la casilla s j es la de entrada de la casilla
t j. Si de cada casilla sale a lo sumo una unión, las m igualdades entre las 2c coordenadas son independientes:
en la casilla s j sólo se leen la forma de salida, con el coeficiente de j, y la de entrada, y son
independientes. Así la red está bien formada con el exponente 2c − m, tanto si la cadena es abierta como si es
un polígono cerrado. -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste
open ReinasExistencia (Plano)
noncomputable section
open scoped Classical

/-! ## 1. Las igualdades de una cadena son independientes -/

/-- Las formas de dos familias distintas son independientes. -/
theorem pb_formas {F G : Fam} (h : F ≠ G) {x y : ℝ} (e0 : x * cf G 0 = y * cf F 0)
    (e1 : x * cf G 1 = y * cf F 1) : x = 0 := by
  cases F <;> cases G <;> simp [cf] at h e0 e1 ⊢ <;> linarith

/-- c casillas con m uniones: la línea de la familia H j de la casilla s j es también la de la casilla t j. -/
def pb_red {c m : ℕ} (s t : Fin m → Fin c) (H : Fin m → Fam) : RedCasillas where
  c := c
  a := 0
  ecs := List.ofFn fun j => .cc (H j) (s j) (t j)
  r := 0
  lee := Fin.elim0
  peso := 1
  d := 2*c - m

variable {c m : ℕ} {s t : Fin m → Fin c} {F G : Fin c → Fam}

theorem pb_indep (hs : Function.Injective s) (hFG : ∀ v, F v ≠ G v) (hst : ∀ j, G (s j) = F (t j)) :
    LinearIndependent ℝ fun j => (IgualdadRC.cc (a := 0) (G (s j)) (s j) (t j)).forma := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have k (e : Fin 2) : g i * cf (G (s i)) e = (∑ j, if s i = t j then g j else 0) * cf (F (s i)) e := by
    have h := congrFun hg (.inl (s i,e))
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,IgualdadRC.forma,mul_sub,
      sum_sub_distrib] at h
    rw [sub_eq_zero,sum_eq_single i (fun j _ hj => by rw [if_neg fun k => hj (hs k.symm),mul_zero]) (by simp),
      if_pos rfl] at h
    rw [h,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    by_cases k : s i = t j
    · rw [if_pos k,if_pos k,hst,← k]
    · rw [if_neg k,if_neg k,mul_zero,zero_mul]
  exact pb_formas (hFG (s i)) (k 0) (k 1)

/-- La red de una cadena está bien formada. -/
theorem pb_red_bien (hs : Function.Injective s) (hFG : ∀ v, F v ≠ G v) (hst : ∀ j, G (s j) = F (t j)) :
    (pb_red s t fun j => G (s j)).Bien := by
  have hm : m ≤ c := by simpa using Fintype.card_le_of_injective s hs
  have hr : (pb_red s t fun j => G (s j)).rango = m := by
    have e : (Set.range fun i : Fin (pb_red s t fun j => G (s j)).ecs.length =>
        ((pb_red s t fun j => G (s j)).ecs.get i).forma) =
          Set.range fun j => (IgualdadRC.cc (a := 0) (G (s j)) (s j) (t j)).forma := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        obtain ⟨j,hj⟩ := List.mem_ofFn.mp (List.get_mem (pb_red s t fun j => G (s j)).ecs i)
        exact ⟨j,congrArg IgualdadRC.forma hj⟩
      · rintro ⟨j,rfl⟩
        obtain ⟨i,hi⟩ := List.get_of_mem (List.mem_ofFn.mpr ⟨j,rfl⟩ :
          IgualdadRC.cc (G (s j)) (s j) (t j) ∈ (pb_red s t fun j => G (s j)).ecs)
        exact ⟨i,congrArg IgualdadRC.forma hi⟩
    unfold RedCasillas.rango
    rw [e]
    exact (finrank_span_eq_card (pb_indep hs hFG hst)).trans (Fintype.card_fin m)
  refine ⟨?_,fun _ _ _ _ u _ => Fin.elim0 u⟩
  rw [hr]
  change 2*c - m + m = 2*c + 0
  omega

/-! ## 2. El límite de una cadena -/

/-- La suma normalizada de una cadena con una tabla muestreada en cada casilla y las familias fijas. -/
theorem pb_cadena (hc : 0 < c) (hs : Function.Injective s) (hFG : ∀ v, F v ≠ G v)
    (hst : ∀ j, G (s j) = F (t j)) {P : Fin c → ∀ n, Fin n → Fin n → ℝ} (hP : ∀ v, MuestraTabla (P v)) :
    ∃ τ, Plano (fun n => (1/(n:ℝ))^(2*c-m) * ∑ e : Fin c → Fin n × Fin n, (∏ v, P v n (e v).1 (e v).2) *
      ∏ j, delta (lineaC n (G (s j)) (e (s j))) (lineaC n (F (t j)) (e (t j)))) τ := by
  choose p hp using fun v => (hP v).perfil
  obtain ⟨τ,h⟩ := pb_malla (pb_red s t fun j => G (s j)) (pb_red_bien hs hFG hst) hc p P hp
  refine ⟨τ,fc_plano_congr (fun n _ => ?_) h⟩
  rw [one_div_pow,one_div_mul_eq_div]
  change _/(n:ℝ)^(2*c-m) = _
  congr 1
  unfold RedCasillas.indices
  haveI : Unique (Fin (pb_red s t fun j => G (s j)).a → Fin n) := inferInstanceAs (Unique (Fin 0 → Fin n))
  rw [sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_unique]
  have k (u : Fin 0 → Fin n) : (∀ E ∈ (pb_red s t fun j => G (s j)).ecs, E.cumple (n := n) (e,u)) ↔
      ∀ j, lineaC n (G (s j)) (e (s j)) = lineaC n (F (t j)) (e (t j)) := by
    refine Iff.trans (List.forall_mem_ofFn_iff (f := fun j => IgualdadRC.cc (a := 0) (G (s j)) (s j) (t j))
      (P := fun E => E.cumple (n := n) (e,u))) (forall_congr' fun j => ?_)
    simp only [IgualdadRC.cumple,lineaC,Prod.mk.injEq,hst j,true_and]
  by_cases g : ∀ j, lineaC n (G (s j)) (e (s j)) = lineaC n (F (t j)) (e (t j))
  · rw [if_pos ((k _).mpr g),prod_eq_one (s := univ) (f := fun j => delta (lineaC n (G (s j)) (e (s j)))
      (lineaC n (F (t j)) (e (t j)))) fun j _ => if_pos (g j),mul_one]
    rfl
  · rw [if_neg (mt (k _).mp g)]
    obtain ⟨j,hj⟩ := not_forall.mp g
    rw [prod_eq_zero (mem_univ j) (if_neg hj),mul_zero]

/-! ## 3. Suma en las familias -/

/-- Una casilla con la familia por la que se entra en ella y aquella por la que se sale. -/
abbrev pb_Paso (n : ℕ) := (Fin n × Fin n) × (Fam × Fam)

/-- Dos pasos seguidos: la línea por la que se sale del primero es la de entrada del segundo. -/
def pb_J (n : ℕ) (q q' : pb_Paso n) : ℝ := delta (lineaC n q.2.2 q.1) (lineaC n q'.2.1 q'.1)

/-- El peso de un paso: nulo si entra y sale por la misma familia. -/
def pb_W (A : Fam → Fam → ∀ n, Fin n → Fin n → ℝ) (n : ℕ) (q : pb_Paso n) : ℝ :=
  if q.2.1 = q.2.2 then 0 else A q.2.1 q.2.2 n q.1.1 q.1.2

/-- La suma normalizada en todas las cadenas, con una tabla muestreada para cada casilla y cada pareja de
familias, tiene límite con error o(1/n). -/
theorem pb_pasos (hc : 0 < c) (hs : Function.Injective s) {A : Fin c → Fam → Fam → ∀ n, Fin n → Fin n → ℝ}
    (hA : ∀ v F G, MuestraTabla (A v F G)) (κ : (Fin c → Fam × Fam) → ℝ) :
    ∃ τ, Plano (fun n => (1/(n:ℝ))^(2*c-m) * ∑ q : Fin c → pb_Paso n, κ (fun v => (q v).2) *
      ((∏ v, pb_W (A v) n (q v)) * ∏ j, pb_J n (q (s j)) (q (t j)))) τ := by
  have h (H : Fin c → Fam × Fam) : ∃ τ, Plano (fun n => (1/(n:ℝ))^(2*c-m) *
      ∑ e : Fin c → Fin n × Fin n, (∏ v, pb_W (A v) n (e v,H v)) *
        ∏ j, pb_J n (e (s j),H (s j)) (e (t j),H (t j))) τ := by
    by_cases h1 : ∃ v, (H v).1 = (H v).2
    · obtain ⟨v,hv⟩ := h1
      refine ⟨0,fc_plano_congr (fun n _ => ?_) (fc_plano_const 0)⟩
      refine (mul_eq_zero_of_right _ (sum_eq_zero fun e _ => mul_eq_zero_of_left ?_ _)).symm
      exact prod_eq_zero (mem_univ v) (if_pos hv)
    by_cases h2 : ∃ j, (H (s j)).2 ≠ (H (t j)).1
    · obtain ⟨j,hj⟩ := h2
      refine ⟨0,fc_plano_congr (fun n _ => ?_) (fc_plano_const 0)⟩
      refine (mul_eq_zero_of_right _ (sum_eq_zero fun e _ => mul_eq_zero_of_right _ ?_)).symm
      exact prod_eq_zero (mem_univ j) (if_neg fun k => hj (congrArg Prod.fst k))
    push_neg at h1 h2
    obtain ⟨τ,hτ⟩ := pb_cadena (F := fun v => (H v).1) (G := fun v => (H v).2) hc hs h1 h2
      (P := fun v => A v (H v).1 (H v).2) fun v => hA v _ _
    refine ⟨τ,fc_plano_congr (fun n _ => ?_) hτ⟩
    congr 1
    refine sum_congr rfl fun e _ => ?_
    congr 1
    exact prod_congr rfl fun v _ => (if_neg (h1 v)).symm
  choose τ hτ using h
  refine ⟨∑ H, κ H * τ H,fc_plano_congr (fun n _ => ?_)
    (fc_plano_sum univ fun H _ => fc_plano_mul (fc_plano_const (κ H)) (hτ H))⟩
  rw [Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin c) (fun _ => Fin n × Fin n) fun _ => Fam × Fam)
    (fun q : Fin c → pb_Paso n => κ (fun v => (q v).2) *
      ((∏ v, pb_W (A v) n (q v)) * ∏ j, pb_J n (q (s j)) (q (t j))))
    (fun z => κ z.2 * ((∏ v, pb_W (A v) n (z.1 v,z.2 v)) *
      ∏ j, pb_J n (z.1 (s j),z.2 (s j)) (z.1 (t j),z.2 (t j)))) fun q => rfl]
  rw [Fintype.sum_prod_type,sum_comm,mul_sum]
  refine sum_congr rfl fun H _ => ?_
  dsimp only
  rw [← mul_sum]
  ring

end
end ReinasTercero
#print axioms ReinasTercero.pb_pasos
