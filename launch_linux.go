package main

import (
	"fmt"
	"os/exec"
)

func hide(c *exec.Cmd) {}
func openUI(s string)  { fmt.Println(s) }
